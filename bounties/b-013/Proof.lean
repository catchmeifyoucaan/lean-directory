import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

/-- Candidate for b-013 (statement withheld; title: "A successful instruction
writes only the quota account's 72 data bytes"). Core reusable form: both
handlers write only within `inSpan (dataPtr quota) 72`, plus an entrypoint
corollary naming the parsed quota account existentially. -/

private theorem writeDataU64_within72 (quota : AccountView) (off v : UInt64)
    (hoff : off.toNat + 8 ≤ 72)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have haddr : (quota + (ABI.accDataOffset + off)).toNat
      = (AccountView.dataPtr quota).toNat + off.toNat := by
    have e : quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off := by
      unfold AccountView.dataPtr
      rw [UInt64.add_assoc]
    rw [e, u64_add_toNat_noWrap (by omega)]
  refine WritesWithin.weaken (fun x hx => ?_)
    (WritesWithin.writeDataU64 quota off v (by rw [haddr]; omega))
  unfold inSpan at hx ⊢
  rw [haddr] at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  rw [h8] at hx; rw [h72]
  constructor <;> omega

private theorem pubkeyCopy_within72 (quota authority : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + authorityOffset)
        (AccountView.keyPtr authority)) := by
  have haddr : (AccountView.dataPtr quota + authorityOffset).toNat
      = (AccountView.dataPtr quota).toNat + 8 := by
    have hauth : authorityOffset.toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), hauth]
  refine WritesWithin.weaken (fun x hx => ?_)
    (WritesWithin.pubkeyCopy _ _ (by rw [haddr]; omega))
  unfold inSpan at hx ⊢
  rw [haddr] at hx
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  rw [h32] at hx; rw [h72]
  constructor <;> omega

theorem cand_b013_initialize_writesWithin (quota authority : AccountView)
    (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireSigner quota)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.require _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.require _ _)) fun _ =>
    WritesWithin.bind (pubkeyCopy_within72 quota authority fits) fun _ =>
    WritesWithin.bind (writeDataU64_within72 quota budgetOffset budget (by decide) fits) fun _ =>
    WritesWithin.bind (writeDataU64_within72 quota perRequestOffset perRequest (by decide) fits) fun _ =>
    WritesWithin.bind (writeDataU64_within72 quota reservedOffset 0 (by decide) fits) fun _ =>
    WritesWithin.bind (writeDataU64_within72 quota sequenceOffset 1 (by decide) fits) fun _ =>
    writeDataU64_within72 quota 0 1 (by decide) fits

private theorem reserve_pureM (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (reserve budget perRequest reserved expected sequence amount) := by
  intro s a s' h
  unfold reserve at h
  split at h
  · simp [SolanaM.fail] at h
  split at h
  · simp [SolanaM.fail] at h
  split at h
  · simp [SolanaM.fail] at h
  split at h
  · simp [SolanaM.fail] at h
  · simp [SolanaM.pure] at h
    exact h.2.symm

theorem cand_b013_reserve_writesWithin (quota authority : AccountView)
    (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.require _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.requireKeyEq _ _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota budgetOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota perRequestOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota reservedOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (PureM.readDataU64 quota sequenceOffset)) fun _ =>
    WritesWithin.bind (WritesWithin.of_pureM_any _ (reserve_pureM _ _ _ _ _ _)) fun values =>
    WritesWithin.bind (writeDataU64_within72 quota reservedOffset values.1 (by decide) fits) fun _ =>
    writeDataU64_within72 quota sequenceOffset values.2 (by decide) fits

/-- Entrypoint form: a successful instruction changes no byte outside the
parsed quota account's 72 data bytes (given the span does not wrap). -/
theorem cand_b013_entrypoint_frame (input : Ptr) (state result : SvmState)
    (h : entrypoint input state = .ok () result) :
    ∃ quota authority ix programId,
      Input.parse2 input state = .ok (quota, authority, ix, programId) state ∧
      ((AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64 →
        ∀ x : UInt64, ¬ inSpan (AccountView.dataPtr quota) 72 x →
          result.mem x = state.mem x) := by
  unfold entrypoint at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨count, s1, h1, h⟩
  have hs1 : s1 = state := PureM.eq_state (PureM.numAccounts input) h1
  rw [hs1] at h
  rcases h with ⟨_, s2, h2, h⟩
  have hs2 : s2 = state := PureM.eq_state (PureM.require _ _) h2
  rw [hs2] at h
  rcases h with ⟨⟨quota, authority, ix, programId⟩, s3, h3, h⟩
  have hs3 : s3 = state := PureM.eq_state (PureM.parse2 input) h3
  rw [hs3] at h
  rw [hs3] at h3
  refine ⟨quota, authority, ix, programId, h3, fun fits x hx => ?_⟩
  -- remaining steps are pure until the final handler dispatch
  rcases h with ⟨_, s4, h4, h⟩
  have hs4 : s4 = state := PureM.eq_state (PureM.require _ _) h4
  rw [hs4] at h
  rcases h with ⟨_, s5, h5, h⟩
  have hs5 : s5 = state := PureM.eq_state (PureM.requireNonDup quota) h5
  rw [hs5] at h
  rcases h with ⟨_, s6, h6, h⟩
  have hs6 : s6 = state := PureM.eq_state (PureM.requireNonDup authority) h6
  rw [hs6] at h
  rcases h with ⟨_, s7, h7, h⟩
  have hs7 : s7 = state := PureM.eq_state (PureM.requireWritable quota) h7
  rw [hs7] at h
  rcases h with ⟨_, s8, h8, h⟩
  have hs8 : s8 = state := PureM.eq_state (PureM.requireSigner authority) h8
  rw [hs8] at h
  rcases h with ⟨_, s9, h9, h⟩
  have hs9 : s9 = state := PureM.eq_state (PureM.requireKeyEq _ _ _) h9
  rw [hs9] at h
  rcases h with ⟨size, s10, h10, h⟩
  have hs10 : s10 = state := PureM.eq_state (PureM.dataLen quota) h10
  rw [hs10] at h
  rcases h with ⟨_, s11, h11, h⟩
  have hs11 : s11 = state := PureM.eq_state (PureM.require _ _) h11
  rw [hs11] at h
  rcases h with ⟨operation, s12, h12, h⟩
  have hs12 : s12 = state := PureM.eq_state (PureM.loadU64 ix.ptr 0) h12
  rw [hs12] at h
  rcases h with ⟨first, s13, h13, h⟩
  have hs13 : s13 = state := PureM.eq_state (PureM.loadU64 ix.ptr 8) h13
  rw [hs13] at h
  rcases h with ⟨second, s14, h14, h⟩
  have hs14 : s14 = state := PureM.eq_state (PureM.loadU64 ix.ptr 16) h14
  rw [hs14] at h
  by_cases hop1 : operation == 1
  · simp only [hop1, ↓reduceIte] at h
    exact WritesWithin.frame
      (cand_b013_initialize_writesWithin quota authority first second fits) h hx
  · simp only [hop1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hop2 : operation == 2
    · simp only [hop2, ↓reduceIte] at h
      exact WritesWithin.frame
        (cand_b013_reserve_writesWithin quota authority first second fits) h hx
    · simp only [hop2, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
      cases h

/-- No execution path fails with code 0 (all fail sites use nonzero codes,
    loads/stores never fail), so `runEntry = (0, _)` means success. -/
def NoZeroErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (c : UInt64) (s' : SvmState), m s = .err c s' → c ≠ 0

namespace NoZeroErr

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoZeroErr m) (hf : ∀ a, NoZeroErr (f a)) : NoZeroErr (m >>= f) := by
  intro s c s' h
  change SolanaM.bind m f s = .err c s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c' st =>
    rw [hm_eq] at h
    have hne := hm s c' st hm_eq
    cases h
    exact hne
  | ok a s1 =>
    rw [hm_eq] at h
    exact hf a s1 c s' h

theorem pure {α : Type} (a : α) : NoZeroErr (Pure.pure a : SolanaM α) := by
  intro s c s' h; cases h

theorem fail {α : Type} {code : UInt64} (hc : code ≠ 0) :
    NoZeroErr (SolanaM.fail code : SolanaM α) := by
  intro s c s' h
  unfold SolanaM.fail at h
  cases h
  exact hc

theorem require {cond : Bool} {code : UInt64} (hc : code ≠ 0) :
    NoZeroErr (SolanaM.require cond code) := by
  intro s c s' h
  unfold SolanaM.require at h
  cases cond <;> cases h <;> exact hc

theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → NoZeroErr t) (he : b = false → NoZeroErr e) :
    NoZeroErr (if b then t else e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

theorem rawLoadU8 (ptr : Ptr) : NoZeroErr (LeanSVM.rawLoadU8 ptr) := by
  intro s c s' h; cases h

theorem rawLoadU64 (ptr : Ptr) : NoZeroErr (LeanSVM.rawLoadU64 ptr) := by
  intro s c s' h; cases h

theorem loadU64 (ptr : Ptr) (off : UInt64 := 0) : NoZeroErr (LeanSVM.loadU64 ptr off) :=
  rawLoadU64 (ptr + off)

theorem rawStoreU64 (ptr : Ptr) (val : UInt64) : NoZeroErr (LeanSVM.rawStoreU64 ptr val) := by
  intro s c s' h; cases h

theorem pubkeyEq (p1 p2 : Ptr) : NoZeroErr (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem pubkeyCopy (dst src : Ptr) : NoZeroErr (LeanSVM.pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  refine bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => rawStoreU64 _ _

theorem requireKeyEq (p1 p2 : Ptr) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (LeanSVM.requireKeyEq p1 p2 err) :=
  bind (pubkeyEq p1 p2) (fun _ => require herr)

theorem isSigner (acc : AccountView) : NoZeroErr (AccountView.isSigner acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem isWritable (acc : AccountView) : NoZeroErr (AccountView.isWritable acc) :=
  bind (rawLoadU8 _) (fun _ => pure _)

theorem requireSigner (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireSigner acc err) :=
  bind (isSigner acc) (fun _ => require herr)

theorem requireWritable (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireWritable acc err) :=
  bind (isWritable acc) (fun _ => require herr)

theorem requireNonDup (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireNonDup acc err) :=
  bind (rawLoadU8 _) (fun _ => require herr)

theorem dataLen (acc : AccountView) : NoZeroErr (AccountView.dataLen acc) :=
  rawLoadU64 _

theorem readDataU64 (acc : AccountView) (off : UInt64) :
    NoZeroErr (AccountView.readDataU64 acc off) :=
  rawLoadU64 _

theorem writeDataU64 (acc : AccountView) (off v : UInt64) :
    NoZeroErr (AccountView.writeDataU64 acc off v) :=
  rawStoreU64 _ _

theorem nextCursor (acc : AccountView) : NoZeroErr (AccountView.nextCursor acc) :=
  bind (rawLoadU8 _) fun _ => cond _ (fun _ => bind (rawLoadU64 _) fun _ => pure _)
    (fun _ => pure _)

theorem numAccounts (input : Ptr) : NoZeroErr (Input.numAccounts input) :=
  rawLoadU64 input

theorem skipAccounts (cursor : Ptr) (rem : UInt64) :
    NoZeroErr (Input.skipAccounts cursor rem) := by
  intro s c s' h
  suffices ∀ n : Nat, ∀ (r : UInt64) (cur : Ptr), r.toNat = n →
      Input.skipAccounts cur r s = .err c s' → c ≠ 0 from
    this rem.toNat rem cursor rfl h
  intro n
  induction n with
  | zero =>
    intro r cur hr herr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at herr
    unfold Input.skipAccounts at herr
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at herr
    cases herr
  | succ k ih =>
    intro r cur hr herr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at herr
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind] at herr
    cases hnc : AccountView.nextCursor cur s with
    | err e st =>
      rw [hnc] at herr
      have hne := nextCursor cur s e st hnc
      cases herr
      exact hne
    | ok nxt s1 =>
      rw [hnc] at herr
      have hs1 : s1 = s := PureM.nextCursor cur s nxt s1 hnc
      rw [hs1] at herr
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (r - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      exact ih (r - 1) nxt hrsub herr

theorem parse2 (input : Ptr) : NoZeroErr (Input.parse2 input) :=
  bind (numAccounts input) fun _ => bind (require (by decide)) fun _ =>
  bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
  bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NoZeroErr (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  intro s c s' h
  unfold Foundra.SpendQuota.reserve at h
  by_cases h1 : sequence ≠ expected
  · simp [h1, SolanaM.fail] at h
    rw [← h.1]; decide
  by_cases h2 : amount = 0 ∨ perRequest < amount
  · simp [h1, h2, SolanaM.fail] at h
    rw [← h.1]; decide
  by_cases h3 : reserved + amount < reserved ∨ expected + 1 ≤ expected
  · simp [h1, h2, h3, SolanaM.fail] at h
    rw [← h.1]; decide
  by_cases h4 : budget < reserved + amount
  · simp [h1, h2, h3, h4, SolanaM.fail] at h
    rw [← h.1]; decide
  · simp [h1, h2, h3, h4, SolanaM.pure] at h

theorem initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    NoZeroErr (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine bind (requireSigner quota (by decide)) fun _ =>
    bind (readDataU64 quota 0) fun _ =>
    bind (require (by decide)) fun _ =>
    bind (require (by decide)) fun _ =>
    bind (pubkeyCopy _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    writeDataU64 quota _ _

theorem reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    NoZeroErr (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine bind (readDataU64 quota 0) fun _ =>
    bind (require (by decide)) fun _ =>
    bind (requireKeyEq _ _ (by decide)) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (readDataU64 quota _) fun _ =>
    bind (reserve _ _ _ _ _ _) fun _ =>
    bind (writeDataU64 quota _ _) fun _ =>
    writeDataU64 quota _ _

theorem entrypoint (input : Ptr) : NoZeroErr (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine bind (numAccounts input) fun _ =>
    bind (require (by decide)) fun _ =>
    bind (parse2 input) fun ⟨quota, authority, ix, programId⟩ =>
    bind (require (by decide)) fun _ =>
    bind (requireNonDup quota (by decide)) fun _ =>
    bind (requireNonDup authority (by decide)) fun _ =>
    bind (requireWritable quota (by decide)) fun _ =>
    bind (requireSigner authority (by decide)) fun _ =>
    bind (requireKeyEq _ _ (by decide)) fun _ =>
    bind (dataLen quota) fun _ =>
    bind (require (by decide)) fun _ =>
    bind (loadU64 ix.ptr 0) fun operation =>
    bind (loadU64 ix.ptr 8) fun first =>
    bind (loadU64 ix.ptr 16) fun second =>
    cond _ (fun _ => initializeQuota quota authority first second) fun _ =>
    cond _ (fun _ => reserveQuota quota authority first second) fun _ =>
    fail (by decide)

end NoZeroErr

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hok : entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases h : entrypoint input state with
    | ok u s' =>
      cases u
      rw [h] at accepted
      cases accepted
      rfl
    | err c s' =>
      rw [h] at accepted
      have hne := NoZeroErr.entrypoint input state c s' h
      cases accepted
      exact absurd rfl hne
  obtain ⟨quota, authority, ix, programId, hparse, hframe⟩ :=
    cand_b013_entrypoint_frame input state result hok
  have hquota : quota = Input.firstAccount input := by
    unfold Input.parse2 at hparse
    simp only [bind_ok_iff] at hparse
    rcases hparse with ⟨n, s1, -, hparse⟩
    rcases hparse with ⟨-, s2, -, hparse⟩
    rcases hparse with ⟨acc1, s3, -, hparse⟩
    rcases hparse with ⟨after1, s4, -, hparse⟩
    rcases hparse with ⟨after, s5, -, hparse⟩
    rcases hparse with ⟨ixLen, s6, -, hparse⟩
    cases hparse
    rfl
  have hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64 := by
    rw [hquota]; exact fits
  have hout : ¬ inSpan (AccountView.dataPtr quota) 72 addr := by
    rw [hquota]
    unfold inSpan
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [h72]
    omega
  exact hframe hfits addr hout
