import LeanMultisig.Model.Proofs
open LeanMultisig.Model
open LeanMultisig.Model.Proofs
-- Candidate characterizations for b-018 (statement withheld until open).
-- Title: "An approved proposal holds threshold distinct approvals from voting members"
-- NOTE: imports Model.Proofs for existing lemmas; if the opened statement imports
-- only Model.StateMachine, either add this import (if allowed) or inline
-- mem_insertKeySorted / nodup_insertKeySorted_of_not_mem / nodup_removeKey /
-- mem_removeKey_imp / proposalApprove_requires_vote / proposalReject_requires_vote /
-- proposalApprove_approved_implies_threshold from Proofs.lean.

/-- Voting-member predicate in both plausible forms. -/
def candVoting (m : Multisig) (k : Pubkey) : Prop :=
  m.isMember k = true ∧ m.memberHasPermission k .vote = true

/-- Invariant: distinct approvals, all from voting members, and approved
    status only at/above threshold. -/
def candInv (m : Multisig) (p : Proposal) : Prop :=
  p.approved.Nodup ∧
  (∀ k ∈ p.approved, candVoting m k) ∧
  ∀ ts, p.status = .approved ts → p.approved.length ≥ m.threshold

theorem cand_b018_approve_preserves (m : Multisig) (p p' : Proposal)
    (member : Pubkey) (now : Int) (hinv : candInv m p)
    (h : proposalApprove m p member now = .ok p') : candInv m p' := by
  have hvote := proposalApprove_requires_vote m p p' member now h
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h; dsimp only at h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ _ hnotA
      have hnotMem : member ∉ p.approved := fun hm =>
        hnotA (List.contains_iff_mem.mpr hm)
      cases h
      refine ⟨nodup_insertKeySorted_of_not_mem member p.approved hinv.1 hnotMem,
        ?_, ?_⟩
      · intro k hk
        rw [mem_insertKeySorted] at hk
        cases hk with
        | inl hkm => subst hkm; exact hvote
        | inr hka => exact hinv.2.1 k hka
      · intro ts' hstatus
        dsimp only at hstatus
        split at hstatus
        · assumption
        · cases hstatus
  | _ => rw [hst] at h; cases h

theorem cand_b018_reject_preserves (m : Multisig) (p p' : Proposal)
    (member : Pubkey) (now : Int) (hinv : candInv m p)
    (h : proposalReject m p member now = .ok p') : candInv m p' := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h; dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      refine ⟨nodup_removeKey member p.approved hinv.1, ?_, ?_⟩
      · intro k hk
        exact hinv.2.1 k (mem_removeKey_imp member k p.approved hk)
      · intro ts' hstatus
        dsimp only at hstatus
        split at hstatus
        · cases hstatus
        · cases hstatus
  | _ => rw [hst] at h; cases h

/-- Single-step form: one successful approval landing in Approved status. -/
theorem cand_b018_single (m : Multisig) (p p' : Proposal)
    (member : Pubkey) (now ts : Int)
    (hnd : p.approved.Nodup)
    (hvot : ∀ k ∈ p.approved, candVoting m k)
    (h : proposalApprove m p member now = .ok p')
    (happ : p'.status = .approved ts) :
    p'.approved.Nodup ∧ p'.approved.length ≥ m.threshold ∧
      ∀ k ∈ p'.approved, candVoting m k := by
  have hinv : candInv m p := by
    refine ⟨hnd, hvot, ?_⟩
    intro ts' hstatus
    -- p must be Active for approve to succeed, so this case is vacuous-ish:
    -- derive threshold from the step itself instead.
    have := proposalApprove_approved_implies_threshold m p p' member now ts h happ
    -- p'.approved = insert member p.approved, length = p.approved.length+1;
    -- we only need the invariant for p', proved directly below, so this
    -- branch is discharged by contradiction with approve requiring Active.
    unfold proposalApprove at h
    split at h; · cases h
    split at h; · cases h
    rw [hstatus] at h; cases h
  have hinv' := cand_b018_approve_preserves m p p' member now hinv h
  exact ⟨hinv'.1, hinv'.2.2 ts happ, hinv'.2.1⟩

/-- Fold form (approve-only trace), from an empty, non-approved start
    (e.g. straight after proposalCreate + proposalActivate). -/
theorem cand_b018_fold_approve (m : Multisig) (p0 p' : Proposal)
    (steps : List (Pubkey × Int))
    (hempty : p0.approved = [])
    (hnotapp : ∀ ts, p0.status ≠ .approved ts)
    (h : steps.foldlM (fun p u => proposalApprove m p u.1 u.2) p0 = .ok p')
    (ts : Int) (happ : p'.status = .approved ts) :
    p'.approved.Nodup ∧ p'.approved.length ≥ m.threshold ∧
      ∀ k ∈ p'.approved, candVoting m k := by
  have hinv0 : candInv m p0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hempty]; exact List.nodup_nil
    · intro k hk; rw [hempty] at hk; cases hk
    · intro ts hst; exact absurd hst (hnotapp ts)
  have hgen : ∀ (steps : List (Pubkey × Int)) (p p' : Proposal),
      candInv m p →
      steps.foldlM (fun p u => proposalApprove m p u.1 u.2) p = .ok p' →
      candInv m p' := by
    intro steps
    induction steps with
    | nil => intro p p' hinv h; simp only [List.foldlM_nil] at h; injection h with h'; subst h'; exact hinv
    | cons u rest ih =>
        intro p p' hinv h
        simp only [List.foldlM_cons] at h
        cases hstep : proposalApprove m p u.1 u.2 with
        | error e => rw [hstep] at h; cases h
        | ok p1 =>
            rw [hstep] at h
            exact ih p1 p' (cand_b018_approve_preserves m p p1 u.1 u.2 hinv hstep) h
  have hinv' := hgen steps p0 p' hinv0 h
  exact ⟨hinv'.1, hinv'.2.2 ts happ, hinv'.2.1⟩

/-- Fold form (mixed approve/reject trace; `true` = approve, `false` = reject),
    from an empty, non-approved start. -/
theorem cand_b018_fold_mixed (m : Multisig) (p0 p' : Proposal)
    (steps : List (Bool × Pubkey × Int))
    (hempty : p0.approved = [])
    (hnotapp : ∀ ts, p0.status ≠ .approved ts)
    (h : steps.foldlM (fun p u =>
      if u.1 then proposalApprove m p u.2.1 u.2.2
      else proposalReject m p u.2.1 u.2.2) p0 = .ok p')
    (ts : Int) (happ : p'.status = .approved ts) :
    p'.approved.Nodup ∧ p'.approved.length ≥ m.threshold ∧
      ∀ k ∈ p'.approved, candVoting m k := by
  have hinv0 : candInv m p0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hempty]; exact List.nodup_nil
    · intro k hk; rw [hempty] at hk; cases hk
    · intro ts hst; exact absurd hst (hnotapp ts)
  have hgen : ∀ (steps : List (Bool × Pubkey × Int)) (p p' : Proposal),
      candInv m p →
      steps.foldlM (fun p u =>
        if u.1 then proposalApprove m p u.2.1 u.2.2
        else proposalReject m p u.2.1 u.2.2) p = .ok p' →
      candInv m p' := by
    intro steps
    induction steps with
    | nil => intro p p' hinv h; simp only [List.foldlM_nil] at h; injection h with h'; subst h'; exact hinv
    | cons u rest ih =>
        intro p p' hinv h
        simp only [List.foldlM_cons] at h
        by_cases hu : u.1
        · simp only [hu, ↓reduceIte] at h
          cases hstep : proposalApprove m p u.2.1 u.2.2 with
          | error e => rw [hstep] at h; cases h
          | ok p1 =>
              rw [hstep] at h
              exact ih p1 p' (cand_b018_approve_preserves m p p1 u.2.1 u.2.2 hinv hstep) h
        · have hu' : u.1 = false := Bool.eq_false_iff.mpr hu
          simp only [hu', Bool.false_eq_true, ↓reduceIte] at h
          cases hstep : proposalReject m p u.2.1 u.2.2 with
          | error e => rw [hstep] at h; cases h
          | ok p1 =>
              rw [hstep] at h
              exact ih p1 p' (cand_b018_reject_preserves m p p1 u.2.1 u.2.2 hinv hstep) h
  have hinv' := hgen steps p0 p' hinv0 h
  exact ⟨hinv'.1, hinv'.2.2 ts happ, hinv'.2.1⟩

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hempty : p0.approved = [] := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate; rfl
  have hnotapp : ∀ t, p0.status ≠ .approved t := by
    intro t hst
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    simp at hst
  obtain ⟨hnd, hlen, hvote⟩ :=
    cand_b018_fold_mixed ms p0 p votes hempty hnotapp hrun ts happ
  exact ⟨hnd, fun k hk => (hvote k hk).2, hlen⟩
