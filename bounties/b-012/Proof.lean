import FoundraSpendQuota

open LeanSVM LeanSVM.Verify Foundra.SpendQuota

/-- Every error code this computation can return is nonzero, so a `runEntry`
exit code of `0` really means success. -/
private def NoZeroErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (code : UInt64) (s' : SvmState), m s = .err code s' → code ≠ 0

private theorem NoZeroErr.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoZeroErr m) (hf : ∀ a, NoZeroErr (f a)) : NoZeroErr (m >>= f) := by
  intro s code s' h
  cases hm' : m s with
  | err c t =>
    simp [Bind.bind, SolanaM.bind, hm'] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hm s _ _ hm'
  | ok a t =>
    simp [Bind.bind, SolanaM.bind, hm'] at h
    exact hf a t code s' h

private theorem NoZeroErr.pure {α : Type} (a : α) : NoZeroErr (Pure.pure a : SolanaM α) := by
  intro s code s' h; cases h

private theorem NoZeroErr.fail {α : Type} {code : UInt64} (hcode : code ≠ 0) :
    NoZeroErr (SolanaM.fail code : SolanaM α) := by
  intro s c s' h; cases h; exact hcode

private theorem NoZeroErr.require {cond : Bool} {code : UInt64} (hcode : code ≠ 0) :
    NoZeroErr (SolanaM.require cond code) := by
  unfold SolanaM.require
  cases cond
  · exact NoZeroErr.fail hcode
  · exact NoZeroErr.pure ()

private theorem NoZeroErr.ite {α : Type} {p : Prop} [Decidable p] {t e : SolanaM α}
    (ht : NoZeroErr t) (he : NoZeroErr e) : NoZeroErr (if p then t else e) := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] <;> assumption

private theorem NoZeroErr.rawLoadU8 (ptr : Ptr) : NoZeroErr (rawLoadU8 ptr) := by
  intro s code s' h; cases h

private theorem NoZeroErr.rawLoadU64 (ptr : Ptr) : NoZeroErr (rawLoadU64 ptr) := by
  intro s code s' h; cases h

private theorem NoZeroErr.rawStoreU64 (ptr : Ptr) (v : UInt64) :
    NoZeroErr (rawStoreU64 ptr v) := by
  intro s code s' h; cases h

private theorem noZeroErr_nextCursor (acc : AccountView) :
    NoZeroErr (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine NoZeroErr.bind (NoZeroErr.rawLoadU8 _) fun _ => NoZeroErr.ite ?_ (NoZeroErr.pure _)
  exact NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ => NoZeroErr.pure _

private theorem noZeroErr_skipAccounts (cursor : Ptr) (rem : UInt64) :
    NoZeroErr (Input.skipAccounts cursor rem) := by
  intro s code s' h
  suffices ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n →
      Input.skipAccounts c r s = .err code s' → code ≠ 0 from
    this rem.toNat rem cursor rfl h
  intro n
  induction n with
  | zero =>
    intro r c hr hok
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at hok
    unfold Input.skipAccounts at hok
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok
  | succ k ih =>
    intro r c hr hok
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at hok
    simp only [hne, ↓reduceDIte, Bind.bind, SolanaM.bind] at hok
    cases hnc : AccountView.nextCursor c s with
    | err e st =>
      rw [hnc] at hok
      cases hok
      exact noZeroErr_nextCursor c s code s' hnc
    | ok nxt s1 =>
      rw [hnc] at hok
      have hs1 : s1 = s := PureM.nextCursor c s nxt s1 hnc
      rw [hs1] at hok
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (r - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      exact ih (r - 1) nxt hrsub hok

private theorem noZeroErr_parse2 (input : Ptr) : NoZeroErr (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  refine NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.require (by decide)) fun _ =>
    NoZeroErr.bind (noZeroErr_nextCursor _) fun _ =>
    NoZeroErr.bind (noZeroErr_nextCursor _) fun _ =>
    NoZeroErr.bind (noZeroErr_skipAccounts _ _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.pure _

private theorem noZeroErr_pubkeyEq (p1 p2 : Ptr) : NoZeroErr (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.ite (NoZeroErr.pure _) ?_
  refine NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.ite (NoZeroErr.pure _) ?_
  refine NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.ite (NoZeroErr.pure _) ?_
  exact NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ => NoZeroErr.pure _

private theorem noZeroErr_requireKeyEq (p1 p2 : Ptr) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  exact NoZeroErr.bind (noZeroErr_pubkeyEq p1 p2) fun _ => NoZeroErr.require herr

private theorem noZeroErr_requireSigner (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner AccountView.isSigner
  exact NoZeroErr.bind
    (NoZeroErr.bind (NoZeroErr.rawLoadU8 _) fun _ => NoZeroErr.pure _) fun _ =>
    NoZeroErr.require herr

private theorem noZeroErr_requireWritable (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable AccountView.isWritable
  exact NoZeroErr.bind
    (NoZeroErr.bind (NoZeroErr.rawLoadU8 _) fun _ => NoZeroErr.pure _) fun _ =>
    NoZeroErr.require herr

private theorem noZeroErr_requireNonDup (acc : AccountView) {err : UInt64} (herr : err ≠ 0) :
    NoZeroErr (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  exact NoZeroErr.bind (NoZeroErr.rawLoadU8 _) fun _ => NoZeroErr.require herr

private theorem noZeroErr_pubkeyCopy (dst src : Ptr) : NoZeroErr (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawStoreU64 _ _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawStoreU64 _ _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawStoreU64 _ _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.rawStoreU64 _ _

private theorem noZeroErr_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) :
    NoZeroErr (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota AccountView.readDataU64 AccountView.writeDataU64
  refine NoZeroErr.bind (noZeroErr_requireSigner quota (by decide)) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.require (by decide)) fun _ =>
    NoZeroErr.bind (NoZeroErr.require (by decide)) fun _ =>
    NoZeroErr.bind (noZeroErr_pubkeyCopy _ _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawStoreU64 _ _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawStoreU64 _ _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawStoreU64 _ _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawStoreU64 _ _) fun _ =>
    NoZeroErr.rawStoreU64 _ _

private theorem noZeroErr_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NoZeroErr (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  dsimp only
  exact NoZeroErr.ite (NoZeroErr.fail (by decide)) <|
    NoZeroErr.ite (NoZeroErr.fail (by decide)) <|
    NoZeroErr.ite (NoZeroErr.fail (by decide)) <|
    NoZeroErr.ite (NoZeroErr.fail (by decide)) (NoZeroErr.pure _)

private theorem noZeroErr_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) :
    NoZeroErr (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota AccountView.readDataU64 AccountView.writeDataU64
  refine NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.require (by decide)) fun _ =>
    NoZeroErr.bind (noZeroErr_requireKeyEq _ _ (by decide)) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (noZeroErr_reserve _ _ _ _ _ _) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawStoreU64 _ _) fun _ =>
    NoZeroErr.rawStoreU64 _ _

private theorem noZeroErr_entrypoint (input : Ptr) : NoZeroErr (entrypoint input) := by
  unfold entrypoint Input.numAccounts AccountView.dataLen loadU64
  refine NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.require (by decide)) fun _ =>
    NoZeroErr.bind (noZeroErr_parse2 input) ?_
  rintro ⟨quota, authority, ix, programId⟩
  dsimp only
  refine NoZeroErr.bind (NoZeroErr.require (by decide)) fun _ =>
    NoZeroErr.bind (noZeroErr_requireNonDup quota (by decide)) fun _ =>
    NoZeroErr.bind (noZeroErr_requireNonDup authority (by decide)) fun _ =>
    NoZeroErr.bind (noZeroErr_requireWritable quota (by decide)) fun _ =>
    NoZeroErr.bind (noZeroErr_requireSigner authority (by decide)) fun _ =>
    NoZeroErr.bind (noZeroErr_requireKeyEq _ _ (by decide)) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun _ =>
    NoZeroErr.bind (NoZeroErr.require (by decide)) fun _ =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun operation =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun first =>
    NoZeroErr.bind (NoZeroErr.rawLoadU64 _) fun second =>
    NoZeroErr.ite (noZeroErr_initializeQuota quota authority first second) ?_
  exact NoZeroErr.ite (noZeroErr_reserveQuota quota authority first second)
    (NoZeroErr.fail (by decide))

/-- Candidate lemma for `reserveQuota` alone: success implies the stored
authority key equals the authority account's key. -/
private theorem reserveQuota_key (quota authority : AccountView) (sequence amount : UInt64)
    (state result : SvmState)
    (accepted : SolanaM.runEntry (reserveQuota quota authority sequence amount) state =
      (0, result)) :
    readPubkey state (AccountView.dataPtr quota + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority) := by
  by_cases initialized : state.readU64 (quota + ABI.accDataOffset) = 1
  · by_cases key : readPubkey state (quota + ABI.accDataOffset + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · exact key
    · exfalso
      have keyCheck := (pubkeyEq_ok_iff (quota + ABI.accDataOffset + authorityOffset)
        (AccountView.keyPtr authority)
        (decide (readPubkey state (quota + ABI.accDataOffset + authorityOffset) =
          readPubkey state (AccountView.keyPtr authority))) state state).mpr ⟨rfl, rfl⟩
      have err : SolanaM.runEntry (reserveQuota quota authority sequence amount) state =
          (Err.incorrectProgramId, state) := by
        simp [SolanaM.runEntry, reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64,
          Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, AccountView.dataPtr,
          initialized,
          show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
          key]
      rw [err] at accepted
      simp [Err.incorrectProgramId] at accepted
  · exfalso
    have err : SolanaM.runEntry (reserveQuota quota authority sequence amount) state =
        (Err.uninitializedAccount, state) := by
      simp [SolanaM.runEntry, reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.fail, initialized]
    rw [err] at accepted
    simp [Err.uninitializedAccount] at accepted

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  -- Exit code 0 is genuine success: every entrypoint error code is nonzero.
  have h : entrypoint input state = .ok () result := by
    cases he : entrypoint input state with
    | ok u s' =>
      cases u
      simp [SolanaM.runEntry, he] at accepted
      rw [accepted]
    | err code s' =>
      have hcode : code = 0 := by
        have hfst := congrArg Prod.fst accepted
        simp [SolanaM.runEntry, he] at hfst
        exact hfst
      exact absurd hcode (noZeroErr_entrypoint input state code s' he)
  -- Decompose the entrypoint binds; every step before dispatch is pure.
  unfold entrypoint at h
  obtain ⟨count, s1, hcount, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  unfold Input.numAccounts rawLoadU64 at hcount
  cases hcount
  obtain ⟨_, s2, hreq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  obtain ⟨-, hs⟩ := (require_ok_iff _ _ _ _ _).mp hreq
  subst s2
  obtain ⟨⟨quota, authority', ix, programId⟩, s3, hparse, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  have hs3 : s3 = state := PureM.parse2 input state _ s3 hparse
  subst s3
  -- Identify the parsed accounts: quota is the first account, authority' is
  -- the account `second` identifies.
  have hquota : quota = Input.firstAccount input ∧ authority' = authority := by
    unfold Input.parse2 at hparse
    obtain ⟨n, t1, hn, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
    try dsimp only at hparse
    unfold Input.numAccounts rawLoadU64 at hn
    cases hn
    obtain ⟨_, t2, hreq2, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
    try dsimp only at hparse
    obtain ⟨-, hs⟩ := (require_ok_iff _ _ _ _ _).mp hreq2
    subst t2
    obtain ⟨acc1, t3, hnext, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
    try dsimp only at hparse
    have hacc1 : acc1 = authority ∧ t3 = state := by
      have heq : SvmStep.ok acc1 t3 = SvmStep.ok authority state := hnext.symm.trans second
      cases heq
      exact ⟨rfl, rfl⟩
    obtain ⟨hacc, ht3⟩ := hacc1
    subst acc1
    subst t3
    obtain ⟨after1, t4, hnext2, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
    try dsimp only at hparse
    have ht4 : t4 = state := PureM.nextCursor authority state after1 t4 hnext2
    subst t4
    obtain ⟨after, t5, hskip, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
    try dsimp only at hparse
    have ht5 : t5 = state := PureM.skipAccounts after1 _ state after t5 hskip
    subst t5
    obtain ⟨ixLen, t6, hlen, hparse⟩ := (bind_ok_iff _ _ _ _ _).mp hparse
    try dsimp only at hparse
    unfold rawLoadU64 at hlen
    cases hlen
    cases hparse
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hauth⟩ := hquota
  subst authority'
  obtain ⟨_, s4, hreq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  obtain ⟨-, hs⟩ := (require_ok_iff _ _ _ _ _).mp hreq
  subst s4
  obtain ⟨_, s5, hnd1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  obtain ⟨-, hs⟩ := (requireNonDup_ok_iff _ _ _ _).mp hnd1
  subst s5
  obtain ⟨_, s6, hnd2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  obtain ⟨-, hs⟩ := (requireNonDup_ok_iff _ _ _ _).mp hnd2
  subst s6
  obtain ⟨_, s7, hw, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  obtain ⟨-, hs⟩ := (requireWritable_ok_iff _ _ _ _).mp hw
  subst s7
  obtain ⟨_, s8, hsigner, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  obtain ⟨signer, hs⟩ := (requireSigner_ok_iff _ _ _ _).mp hsigner
  subst s8
  obtain ⟨_, s9, howner, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  obtain ⟨-, hs⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp howner
  subst s9
  obtain ⟨size, s10, hsize, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  unfold AccountView.dataLen rawLoadU64 at hsize
  cases hsize
  obtain ⟨_, s11, hreq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  obtain ⟨-, hs⟩ := (require_ok_iff _ _ _ _ _).mp hreq
  subst s11
  obtain ⟨operation, s12, hop, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  unfold loadU64 rawLoadU64 at hop
  cases hop
  obtain ⟨first, s13, hfirst, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  unfold loadU64 rawLoadU64 at hfirst
  cases hfirst
  obtain ⟨secondVal, s14, hsecond, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try dsimp only at h
  unfold loadU64 rawLoadU64 at hsecond
  cases hsecond
  -- Dispatch: initialize is excluded by version 1, so reserveQuota ran and
  -- its stored-authority key check passed.
  refine ⟨signer, ?_⟩
  by_cases hop1 : (state.readU64 (ix.ptr + 0) == 1) = true
  · rw [ite_eq_left hop1] at h
    exfalso
    have hrun : SolanaM.runEntry
        (initializeQuota (Input.firstAccount input) authority
          (state.readU64 (ix.ptr + 8)) (state.readU64 (ix.ptr + 16))) state =
        (0, result) := by
      unfold SolanaM.runEntry; rw [h]
    have hrej := initializeQuotaRejectsInitialized (Input.firstAccount input) authority
      (state.readU64 (ix.ptr + 8)) (state.readU64 (ix.ptr + 16)) state
      (by rw [initialized]; decide)
    rw [hrun] at hrej
    exact hrej.1 rfl
  · rw [ite_eq_right hop1] at h
    by_cases hop2 : (state.readU64 (ix.ptr + 0) == 2) = true
    · rw [ite_eq_left hop2] at h
      have hrun : SolanaM.runEntry
          (reserveQuota (Input.firstAccount input) authority
            (state.readU64 (ix.ptr + 8)) (state.readU64 (ix.ptr + 16))) state =
          (0, result) := by
        unfold SolanaM.runEntry; rw [h]
      exact reserveQuota_key _ _ _ _ _ _ hrun
    · rw [ite_eq_right hop2] at h
      simp only [SolanaM.fail] at h
      cases h
