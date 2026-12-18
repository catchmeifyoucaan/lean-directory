import Geppetto

open LeanSVM
open LeanSVM.Verify

/-- Exact state equation, no disjointness needed. `s₁` is the state after the
    two lamport writes; the discriminator word is zeroed iff the data length
    read from `s₁` is at least 8, then data_len and the 4 owner words are
    zeroed (owner = System Program). -/
theorem aux_close_exact_state (target recipient : LeanSVM.AccountView)
    (s s' : SvmState)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s.readU8 (target + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (recipient + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (LeanSVM.AccountView.keyPtr target) ≠
        readPubkey s (LeanSVM.AccountView.keyPtr recipient) ∧
    (s.readU64 (recipient + ABI.accLamportsOffset)).toNat +
        (s.readU64 (target + ABI.accLamportsOffset)).toNat < 2 ^ 64 ∧
    let s₁ := (s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
      (recipient + ABI.accLamportsOffset)
      (s.readU64 (recipient + ABI.accLamportsOffset) +
        s.readU64 (target + ABI.accLamportsOffset))
    let s₂ := if s₁.readU64 (target + ABI.accDataLenOffset) ≥ 8 then
        s₁.writeU64 (LeanSVM.AccountView.dataPtr target) 0 else s₁
    s' = ((((s₂.writeU64 (target + ABI.accDataLenOffset) 0).writeU64
      (LeanSVM.AccountView.ownerPtr target) 0).writeU64
      (LeanSVM.AccountView.ownerPtr target + 8) 0).writeU64
      (LeanSVM.AccountView.ownerPtr target + 16) 0).writeU64
      (LeanSVM.AccountView.ownerPtr target + 24) 0 := by
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, hWt⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, hWr⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame with
        | true => cases h
        | false =>
          have hkeys : readPubkey s (LeanSVM.AccountView.keyPtr target) ≠
              readPubkey s (LeanSVM.AccountView.keyPtr recipient) := by
            exact of_decide_eq_false hsp.1.symm
          simp only [Bool.not_false, ↓reduceIte, SolanaM.require, SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h
            have haddspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [haddspec.2.2.2] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.rawLoadU64 LeanSVM.rawStoreU64 at h
            dsimp only [bind, SolanaM.bind] at h
            rw [haddspec.2.1] at h
            refine ⟨hWt, hWr, hkeys, haddspec.1, ?_⟩
            dsimp only
            by_cases hdlen : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset)
                (s.readU64 (recipient + ABI.accLamportsOffset) +
                  s.readU64 (target + ABI.accLamportsOffset))).readU64
                (target + ABI.accDataLenOffset) ≥ 8
            · rw [ite_eq_left hdlen] at h ⊢
              dsimp only [SolanaM.bind] at h
              injection h with _ hs'
              exact hs'.symm
            · rw [ite_eq_right hdlen] at h ⊢
              dsimp only [SolanaM.bind] at h
              injection h with _ hs'
              exact hs'.symm

set_option maxHeartbeats 800000 in
/-- Derived field form: target header (owner..data discriminator, bytes
    40..96) does not wrap and is disjoint from the recipient lamport slot.
    Then target lamports and data_len are 0, all 4 owner words are 0
    (System Program), the discriminator word is 0 if it existed, and the
    recipient gains exactly the target's lamports. -/
theorem aux_close_drains
    (target recipient : LeanSVM.AccountView) (s s' : SvmState)
    (h : Geppetto.AccountView.close target recipient s = .ok () s')
    (htNW : target.toNat + 96 ≤ 2 ^ 64)
    (hrNW : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hsep : spansDisjoint (target + ABI.accOwnerOffset) 56
        (recipient + ABI.accLamportsOffset) 8) :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) +
        s.readU64 (target + ABI.accLamportsOffset) ∧
    (s'.readU64 (recipient + ABI.accLamportsOffset)).toNat =
      (s.readU64 (recipient + ABI.accLamportsOffset)).toNat +
        (s.readU64 (target + ABI.accLamportsOffset)).toNat ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    s'.readU64 (LeanSVM.AccountView.ownerPtr target) = 0 ∧
    s'.readU64 (LeanSVM.AccountView.ownerPtr target + 8) = 0 ∧
    s'.readU64 (LeanSVM.AccountView.ownerPtr target + 16) = 0 ∧
    s'.readU64 (LeanSVM.AccountView.ownerPtr target + 24) = 0 ∧
    (s.readU64 (target + ABI.accDataLenOffset) ≥ 8 →
      s'.readU64 (LeanSVM.AccountView.dataPtr target) = 0) := by
  obtain ⟨_, _, _, hovf, hs'⟩ := aux_close_exact_state target recipient s s' h
  dsimp only at hs'
  have e40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have e72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have e80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have e88 : ABI.accDataOffset.toNat = 88 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e56 : (56 : UInt64).toNat = 56 := rfl
  have e40n : (40 : UInt64).toNat = 40 := rfl
  -- toNat of every target header slot
  have hslot : ∀ off : UInt64, off.toNat ≤ 88 →
      (target + off).toNat = target.toNat + off.toNat :=
    fun off hoff => u64_add_toNat_noWrap (by omega)
  have h40 := hslot ABI.accOwnerOffset (by decide)
  have h72 := hslot ABI.accLamportsOffset (by decide)
  have h80 := hslot ABI.accDataLenOffset (by decide)
  have h88 := hslot ABI.accDataOffset (by decide)
  have hown : ∀ k : UInt64, k.toNat ≤ 24 →
      (LeanSVM.AccountView.ownerPtr target + k).toNat =
        target.toNat + 40 + k.toNat := by
    intro k hk
    have hk40 : (ABI.accOwnerOffset + k).toNat = 40 + k.toNat := by
      have e : ABI.accOwnerOffset = 40 := rfl
      rw [e]; exact u64_add_toNat_noWrap (by omega)
    unfold LeanSVM.AccountView.ownerPtr
    rw [show target + ABI.accOwnerOffset + k = target + (ABI.accOwnerOffset + k) by
      apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc _ _ _]
    rw [hslot _ (by omega), hk40, Nat.add_assoc]
  have hown0 : (LeanSVM.AccountView.ownerPtr target).toNat = target.toNat + 40 := by
    unfold LeanSVM.AccountView.ownerPtr; exact h40
  have hown8 := hown 8 (by decide)
  have hown16 := hown 16 (by decide)
  have hown24 := hown 24 (by decide)
  have hdata : (LeanSVM.AccountView.dataPtr target).toNat = target.toNat + 88 := by
    unfold LeanSVM.AccountView.dataPtr; exact h88
  -- peel one disjoint write off a read
  have peel : ∀ (t : SvmState) (a b v : UInt64),
      a.toNat + 8 ≤ 2 ^ 64 → b.toNat + 8 ≤ 2 ^ 64 →
      spansDisjoint a 8 b 8 → (t.writeU64 a v).readU64 b = t.readU64 b :=
    fun t a b v ha hb hd => readU64_writeU64_disjoint_span t a b v ha hb hd
  -- data_len as read after the lamport writes equals the original data_len
  have hdlenEq : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
        (recipient + ABI.accLamportsOffset)
        (s.readU64 (recipient + ABI.accLamportsOffset) +
          s.readU64 (target + ABI.accLamportsOffset))).readU64
        (target + ABI.accDataLenOffset) =
      s.readU64 (target + ABI.accDataLenOffset) := by
    rw [peel _ _ _ _ hrNW (by omega)
          (by unfold spansDisjoint at hsep ⊢; omega),
        peel _ _ _ _ (by omega) (by omega)
          (by unfold spansDisjoint; omega)]
  rw [hdlenEq] at hs'
  -- disjointness facts (a = write slot, b = read slot), proved once
  have drec : ∀ b : UInt64, target.toNat + 40 ≤ b.toNat → b.toNat + 8 ≤ target.toNat + 96 →
      spansDisjoint (recipient + ABI.accLamportsOffset) 8 b 8 := by
    intro b hb1 hb2; unfold spansDisjoint at hsep ⊢; omega
  have dint : ∀ a b : UInt64,
      target.toNat + 40 ≤ a.toNat → a.toNat + 8 ≤ target.toNat + 96 →
      target.toNat + 40 ≤ b.toNat → b.toNat + 8 ≤ target.toNat + 96 →
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      spansDisjoint a 8 b 8 := by
    intro a b _ _ _ _ hd; unfold spansDisjoint; omega
  have nwT : ∀ a : UInt64, a.toNat + 8 ≤ target.toNat + 96 → a.toNat + 8 ≤ 2 ^ 64 :=
    fun a ha => by omega
  -- slot bounds for omega
  have b72 : (target + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 96 := by omega
  have b80 : (target + ABI.accDataLenOffset).toNat + 8 ≤ target.toNat + 96 := by omega
  have bdata : (LeanSVM.AccountView.dataPtr target).toNat + 8 ≤ target.toNat + 96 := by omega
  have bown0 : (LeanSVM.AccountView.ownerPtr target).toNat + 8 ≤ target.toNat + 96 := by omega
  have bown8 : (LeanSVM.AccountView.ownerPtr target + 8).toNat + 8 ≤ target.toNat + 96 := by omega
  have bown16 : (LeanSVM.AccountView.ownerPtr target + 16).toNat + 8 ≤ target.toNat + 96 := by omega
  have bown24 : (LeanSVM.AccountView.ownerPtr target + 24).toNat + 8 ≤ target.toNat + 96 := by omega
  by_cases hdlen : s.readU64 (target + ABI.accDataLenOffset) ≥ 8
  · rw [ite_eq_left hdlen] at hs'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ b72) (dint _ _ (by omega) bown24 (by omega) b72 (by omega)),
        peel _ _ _ _ (nwT _ bown16) (nwT _ b72) (dint _ _ (by omega) bown16 (by omega) b72 (by omega)),
        peel _ _ _ _ (nwT _ bown8) (nwT _ b72) (dint _ _ (by omega) bown8 (by omega) b72 (by omega)),
        peel _ _ _ _ (nwT _ bown0) (nwT _ b72) (dint _ _ (by omega) bown0 (by omega) b72 (by omega)),
        peel _ _ _ _ (nwT _ b80) (nwT _ b72) (dint _ _ (by omega) b80 (by omega) b72 (by omega)),
        peel _ _ _ _ (nwT _ bdata) (nwT _ b72) (dint _ _ (by omega) bdata (by omega) b72 (by omega)),
        peel _ _ _ _ hrNW (nwT _ b72) (drec _ (by omega) b72),
        SvmState.readU64_writeU64_same]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) hrNW (spansDisjoint_symm (drec _ (by omega) bown24)),
        peel _ _ _ _ (nwT _ bown16) hrNW (spansDisjoint_symm (drec _ (by omega) bown16)),
        peel _ _ _ _ (nwT _ bown8) hrNW (spansDisjoint_symm (drec _ (by omega) bown8)),
        peel _ _ _ _ (nwT _ bown0) hrNW (spansDisjoint_symm (drec _ (by omega) bown0)),
        peel _ _ _ _ (nwT _ b80) hrNW (spansDisjoint_symm (drec _ (by omega) b80)),
        peel _ _ _ _ (nwT _ bdata) hrNW (spansDisjoint_symm (drec _ (by omega) bdata)),
        SvmState.readU64_writeU64_same]
    · have hrec : s'.readU64 (recipient + ABI.accLamportsOffset) =
          s.readU64 (recipient + ABI.accLamportsOffset) +
            s.readU64 (target + ABI.accLamportsOffset) := by
        rw [hs',
          peel _ _ _ _ (nwT _ bown24) hrNW (spansDisjoint_symm (drec _ (by omega) bown24)),
          peel _ _ _ _ (nwT _ bown16) hrNW (spansDisjoint_symm (drec _ (by omega) bown16)),
          peel _ _ _ _ (nwT _ bown8) hrNW (spansDisjoint_symm (drec _ (by omega) bown8)),
          peel _ _ _ _ (nwT _ bown0) hrNW (spansDisjoint_symm (drec _ (by omega) bown0)),
          peel _ _ _ _ (nwT _ b80) hrNW (spansDisjoint_symm (drec _ (by omega) b80)),
          peel _ _ _ _ (nwT _ bdata) hrNW (spansDisjoint_symm (drec _ (by omega) bdata)),
          SvmState.readU64_writeU64_same]
      rw [hrec, u64_add_toNat_noWrap hovf]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ b80) (dint _ _ (by omega) bown24 (by omega) b80 (by omega)),
        peel _ _ _ _ (nwT _ bown16) (nwT _ b80) (dint _ _ (by omega) bown16 (by omega) b80 (by omega)),
        peel _ _ _ _ (nwT _ bown8) (nwT _ b80) (dint _ _ (by omega) bown8 (by omega) b80 (by omega)),
        peel _ _ _ _ (nwT _ bown0) (nwT _ b80) (dint _ _ (by omega) bown0 (by omega) b80 (by omega)),
        SvmState.readU64_writeU64_same]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ bown0) (dint _ _ (by omega) bown24 (by omega) bown0 (by omega)),
        peel _ _ _ _ (nwT _ bown16) (nwT _ bown0) (dint _ _ (by omega) bown16 (by omega) bown0 (by omega)),
        peel _ _ _ _ (nwT _ bown8) (nwT _ bown0) (dint _ _ (by omega) bown8 (by omega) bown0 (by omega)),
        SvmState.readU64_writeU64_same]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ bown8) (dint _ _ (by omega) bown24 (by omega) bown8 (by omega)),
        peel _ _ _ _ (nwT _ bown16) (nwT _ bown8) (dint _ _ (by omega) bown16 (by omega) bown8 (by omega)),
        SvmState.readU64_writeU64_same]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ bown16) (dint _ _ (by omega) bown24 (by omega) bown16 (by omega)),
        SvmState.readU64_writeU64_same]
    · rw [hs', SvmState.readU64_writeU64_same]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ bdata) (dint _ _ (by omega) bown24 (by omega) bdata (by omega)),
        peel _ _ _ _ (nwT _ bown16) (nwT _ bdata) (dint _ _ (by omega) bown16 (by omega) bdata (by omega)),
        peel _ _ _ _ (nwT _ bown8) (nwT _ bdata) (dint _ _ (by omega) bown8 (by omega) bdata (by omega)),
        peel _ _ _ _ (nwT _ bown0) (nwT _ bdata) (dint _ _ (by omega) bown0 (by omega) bdata (by omega)),
        peel _ _ _ _ (nwT _ b80) (nwT _ bdata) (dint _ _ (by omega) b80 (by omega) bdata (by omega)),
        SvmState.readU64_writeU64_same]
  · rw [ite_eq_right hdlen] at hs'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hd => absurd hd hdlen⟩
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ b72) (dint _ _ (by omega) bown24 (by omega) b72 (by omega)),
        peel _ _ _ _ (nwT _ bown16) (nwT _ b72) (dint _ _ (by omega) bown16 (by omega) b72 (by omega)),
        peel _ _ _ _ (nwT _ bown8) (nwT _ b72) (dint _ _ (by omega) bown8 (by omega) b72 (by omega)),
        peel _ _ _ _ (nwT _ bown0) (nwT _ b72) (dint _ _ (by omega) bown0 (by omega) b72 (by omega)),
        peel _ _ _ _ (nwT _ b80) (nwT _ b72) (dint _ _ (by omega) b80 (by omega) b72 (by omega)),
        peel _ _ _ _ hrNW (nwT _ b72) (drec _ (by omega) b72),
        SvmState.readU64_writeU64_same]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) hrNW (spansDisjoint_symm (drec _ (by omega) bown24)),
        peel _ _ _ _ (nwT _ bown16) hrNW (spansDisjoint_symm (drec _ (by omega) bown16)),
        peel _ _ _ _ (nwT _ bown8) hrNW (spansDisjoint_symm (drec _ (by omega) bown8)),
        peel _ _ _ _ (nwT _ bown0) hrNW (spansDisjoint_symm (drec _ (by omega) bown0)),
        peel _ _ _ _ (nwT _ b80) hrNW (spansDisjoint_symm (drec _ (by omega) b80)),
        SvmState.readU64_writeU64_same]
    · have hrec : s'.readU64 (recipient + ABI.accLamportsOffset) =
          s.readU64 (recipient + ABI.accLamportsOffset) +
            s.readU64 (target + ABI.accLamportsOffset) := by
        rw [hs',
          peel _ _ _ _ (nwT _ bown24) hrNW (spansDisjoint_symm (drec _ (by omega) bown24)),
          peel _ _ _ _ (nwT _ bown16) hrNW (spansDisjoint_symm (drec _ (by omega) bown16)),
          peel _ _ _ _ (nwT _ bown8) hrNW (spansDisjoint_symm (drec _ (by omega) bown8)),
          peel _ _ _ _ (nwT _ bown0) hrNW (spansDisjoint_symm (drec _ (by omega) bown0)),
          peel _ _ _ _ (nwT _ b80) hrNW (spansDisjoint_symm (drec _ (by omega) b80)),
          SvmState.readU64_writeU64_same]
      rw [hrec, u64_add_toNat_noWrap hovf]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ b80) (dint _ _ (by omega) bown24 (by omega) b80 (by omega)),
        peel _ _ _ _ (nwT _ bown16) (nwT _ b80) (dint _ _ (by omega) bown16 (by omega) b80 (by omega)),
        peel _ _ _ _ (nwT _ bown8) (nwT _ b80) (dint _ _ (by omega) bown8 (by omega) b80 (by omega)),
        peel _ _ _ _ (nwT _ bown0) (nwT _ b80) (dint _ _ (by omega) bown0 (by omega) b80 (by omega)),
        SvmState.readU64_writeU64_same]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ bown0) (dint _ _ (by omega) bown24 (by omega) bown0 (by omega)),
        peel _ _ _ _ (nwT _ bown16) (nwT _ bown0) (dint _ _ (by omega) bown16 (by omega) bown0 (by omega)),
        peel _ _ _ _ (nwT _ bown8) (nwT _ bown0) (dint _ _ (by omega) bown8 (by omega) bown0 (by omega)),
        SvmState.readU64_writeU64_same]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ bown8) (dint _ _ (by omega) bown24 (by omega) bown8 (by omega)),
        peel _ _ _ _ (nwT _ bown16) (nwT _ bown8) (dint _ _ (by omega) bown16 (by omega) bown8 (by omega)),
        SvmState.readU64_writeU64_same]
    · rw [hs',
        peel _ _ _ _ (nwT _ bown24) (nwT _ bown16) (dint _ _ (by omega) bown24 (by omega) bown16 (by omega)),
        SvmState.readU64_writeU64_same]
    · rw [hs', SvmState.readU64_writeU64_same]

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  have htgtN : target.toNat ≤ 2 ^ 64 - 256 := by
    have hle := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrecN : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have hle := UInt64.le_iff_toNat_le.mp hrec
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have e40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have e72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have e80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have e88 : ABI.accDataOffset.toNat = 88 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e56 : (56 : UInt64).toNat = 56 := rfl
  have h40 : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 :=
    u64_add_toNat_noWrap (by omega)
  have h88 : (target + ABI.accDataOffset).toNat = target.toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hdisjN : spansDisjoint (target + ABI.accOwnerOffset) 56
      (recipient + ABI.accLamportsOffset) 8 := by
    unfold spansDisjoint
    rcases hdisj with hd | hd
    · right
      have hle := UInt64.le_iff_toNat_le.mp hd
      rw [u64_add_toNat_noWrap (by omega : (recipient + ABI.accLamportsOffset).toNat +
        (8 : UInt64).toNat < 2 ^ 64)] at hle
      omega
    · left
      have hle := UInt64.le_iff_toNat_le.mp hd
      rw [u64_add_toNat_noWrap (by omega : (target + ABI.accDataOffset).toNat +
        (8 : UInt64).toNat < 2 ^ 64)] at hle
      omega
  obtain ⟨h1, h2, -, h4, -, -, -, -, -⟩ :=
    aux_close_drains target recipient s s' h (by omega) (by omega) hdisjN
  refine ⟨h1, h2, h4, ?_⟩
  intro k hk
  obtain ⟨-, -, -, -, hs'⟩ := aux_close_exact_state target recipient s s' h
  dsimp only at hs'
  have hkN : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
  have hx : (target + ABI.accOwnerOffset + k).toNat = target.toNat + 40 + k.toNat := by
    rw [u64_add_toNat_noWrap (by omega : (target + ABI.accOwnerOffset).toNat + k.toNat < 2 ^ 64), h40]
  have hown : ∀ c : UInt64, c.toNat ≤ 24 →
      (LeanSVM.AccountView.ownerPtr target + c).toNat = target.toNat + 40 + c.toNat := by
    intro c hc
    have hc40 : (ABI.accOwnerOffset + c).toNat = 40 + c.toNat :=
      u64_add_toNat_noWrap (by omega)
    unfold LeanSVM.AccountView.ownerPtr
    rw [show target + ABI.accOwnerOffset + c = target + (ABI.accOwnerOffset + c) by
      apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc _ _ _]
    rw [u64_add_toNat_noWrap (by omega : target.toNat + (ABI.accOwnerOffset + c).toNat < 2 ^ 64),
      hc40, Nat.add_assoc]
  have hown0 : (LeanSVM.AccountView.ownerPtr target).toNat = target.toNat + 40 := by
    unfold LeanSVM.AccountView.ownerPtr; exact h40
  have hown8 := hown 8 (by decide)
  have hown16 := hown 16 (by decide)
  have hown24 := hown 24 (by decide)
  have peelM : ∀ (t : SvmState) (a x v : UInt64),
      a.toNat + 8 ≤ 2 ^ 64 → ¬ inSpan a 8 x → (t.writeU64 a v).mem x = t.mem x :=
    fun t a x v ha hx' => mem_writeU64_outside_span t a x v ha hx'
  have zeroM : ∀ (t : SvmState) (a x : UInt64),
      a.toNat + 8 < 2 ^ 64 → a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 →
      (t.writeU64 a 0).mem x = 0 :=
    fun t a x ha h1 h2 => LeanSVM.CPI.mem_writeU64_zero_inside t a x ha h1 h2
  by_cases hk8 : k.toNat < 8
  · rw [hs',
      peelM _ _ _ _ (by omega) (by unfold inSpan; omega),
      peelM _ _ _ _ (by omega) (by unfold inSpan; omega),
      peelM _ _ _ _ (by omega) (by unfold inSpan; omega),
      zeroM _ _ _ (by omega) (by omega) (by omega)]
  · by_cases hk16 : k.toNat < 16
    · rw [hs',
        peelM _ _ _ _ (by omega) (by unfold inSpan; omega),
        peelM _ _ _ _ (by omega) (by unfold inSpan; omega),
        zeroM _ _ _ (by omega) (by omega) (by omega)]
    · by_cases hk24 : k.toNat < 24
      · rw [hs',
          peelM _ _ _ _ (by omega) (by unfold inSpan; omega),
          zeroM _ _ _ (by omega) (by omega) (by omega)]
      · rw [hs', zeroM _ _ _ (by omega) (by omega) (by omega)]
