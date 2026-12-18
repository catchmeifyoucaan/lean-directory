import LeanBunker.Action

open LeanSVM LeanSVM.Verify LeanBunker

/-- Candidate for b-019 (statement withheld; title: "Action.decode accepts
only exact encoded lengths and 0 or 1 option flags"). Full characterization:
success leaves state unchanged, tag is the first byte, length is exact for
the variant (SetLockup length determined by the three presence flags), and
every option flag byte read is 0 or 1 matching the view's presence fields. -/

theorem cand_b019_takeOpt {p len off size : UInt64} {s result : SvmState}
    {present : Bool} {valOff next : UInt64}
    (h : Action.takeOpt p len off size s = .ok (present, valOff, next) result) :
    result = s ∧ off < len ∧
      (s.readU8 (p + off) = 0 ∨ s.readU8 (p + off) = 1) ∧
      ((present = false ∧ s.readU8 (p + off) = 0 ∧ next = off + 1) ∨
       (present = true ∧ s.readU8 (p + off) = 1 ∧ valOff = off + 1 ∧
         next = off + 1 + size ∧ off + 1 + size ≤ len)) := by
  unfold Action.takeOpt at h
  simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff] at h
  rcases h with ⟨_, s1, ⟨hoff, hs1⟩, h⟩
  rw [hs1] at h
  rcases h with ⟨flag, s2, ⟨hflag, hs2⟩, h⟩
  rw [hs2] at h
  by_cases h0 : flag == 0
  · simp only [h0, ↓reduceIte, pure_ok_iff, Prod.mk.injEq] at h
    obtain ⟨⟨hp, -, hn⟩, hr⟩ := h
    have hflag0 : s.readU8 (p + off) = 0 := by
      rw [← hflag]; exact beq_iff_eq.mp h0
    refine ⟨hr, by simpa using hoff, Or.inl hflag0, Or.inl ⟨hp, hflag0, hn⟩⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, require_ok_iff,
      pure_ok_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, s3, ⟨hreq, hs3⟩, ⟨⟨hp, hv, hn⟩, hr⟩⟩
    rw [hs3] at hr
    have hflag1 : s.readU8 (p + off) = 1 := by
      rw [← hflag]
      have := hreq
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    have hle : off + 1 + size ≤ len := by
      have := hreq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    refine ⟨hr, by simpa using hoff, Or.inr hflag1,
      Or.inr ⟨hp, hflag1, hv, hn, hle⟩⟩

theorem cand_b019_decode_ok {p len : UInt64} {s result : SvmState} {view : ActionView}
    (h : Action.decode p len s = .ok view result) :
    result = s ∧ 1 ≤ len ∧ view.tag = s.readU8 p ∧
      ((view.tag = 0 ∧ len = 73) ∨
       (view.tag = 1 ∧ len = 65) ∨
       (view.tag = 2 ∧
         len = 36 + (if view.hasUnixTs then 8 else 0) +
           (if view.hasEpoch then 8 else 0) +
           (if view.hasCustodian then 32 else 0) ∧
         (s.readU8 (p + 33) = 0 ∨ s.readU8 (p + 33) = 1) ∧
         (view.hasUnixTs = true ↔ s.readU8 (p + 33) = 1) ∧
         (s.readU8 (p + (34 + (if view.hasUnixTs then 8 else 0))) = 0 ∨
           s.readU8 (p + (34 + (if view.hasUnixTs then 8 else 0))) = 1) ∧
         (view.hasEpoch = true ↔
           s.readU8 (p + (34 + (if view.hasUnixTs then 8 else 0))) = 1) ∧
         (s.readU8 (p + (35 + (if view.hasUnixTs then 8 else 0) +
             (if view.hasEpoch then 8 else 0))) = 0 ∨
           s.readU8 (p + (35 + (if view.hasUnixTs then 8 else 0) +
             (if view.hasEpoch then 8 else 0))) = 1) ∧
         (view.hasCustodian = true ↔
           s.readU8 (p + (35 + (if view.hasUnixTs then 8 else 0) +
             (if view.hasEpoch then 8 else 0))) = 1)) ∨
       (view.tag = 3 ∧ len = 899) ∨
       (view.tag = 4 ∧ len = 2)) := by
  unfold Action.decode at h
  simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff] at h
  rcases h with ⟨_, s1, ⟨hlen1, hs1⟩, h⟩
  rw [hs1] at h
  rcases h with ⟨tag, s2, ⟨htag, hs2⟩, h⟩
  rw [hs2] at h
  have hlen : 1 ≤ len := by
    have := hlen1
    simp only [ge_iff_le, decide_eq_true_eq] at this
    exact this
  -- dispatch on the tag byte
  by_cases h0 : tag == Action.TAG_WITHDRAW
  · simp only [h0, ↓reduceIte, bind_ok_iff, require_ok_iff, loadU64_ok_iff,
      pure_ok_iff] at h
    rcases h with ⟨_, s3, ⟨hreq, hs3⟩, ⟨lamports, s4, ⟨-, hs4⟩, ⟨hview, hr⟩⟩⟩
    rw [hs4, hs3] at hr
    have htag0 : tag = 0 := beq_iff_eq.mp h0
    have hlen73 : len = 73 := by
      have := hreq; simp only [beq_iff_eq] at this; exact this
    refine ⟨hr, hlen, ?_, Or.inl ⟨?_, hlen73⟩⟩
    · rw [hview]; simp [htag]
    · rw [hview]; simp [htag0]
  by_cases h1 : tag == Action.TAG_AUTHORIZE_WITHDRAWER
  · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, require_ok_iff,
      pure_ok_iff] at h
    rcases h with ⟨_, s3, ⟨hreq, hs3⟩, ⟨hview, hr⟩⟩
    rw [hs3] at hr
    have htag1 : tag = 1 := beq_iff_eq.mp h1
    have hlen65 : len = 65 := by
      have := hreq; simp only [beq_iff_eq] at this; exact this
    refine ⟨hr, hlen, ?_, Or.inr (Or.inl ⟨?_, hlen65⟩)⟩
    · rw [hview]; simp [htag]
    · rw [hview]; simp [htag1]
  by_cases h2 : tag == Action.TAG_SET_LOCKUP
  · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨⟨hasUnixTs, tsOff, o1⟩, s3, h3, h⟩
    obtain ⟨hs3, -, hflagU, hcaseU⟩ := cand_b019_takeOpt h3
    rw [hs3] at h
    rcases h with ⟨⟨hasEpoch, epOff, o2⟩, s4, h4, h⟩
    obtain ⟨hs4, -, hflagE, hcaseE⟩ := cand_b019_takeOpt h4
    rw [hs4] at h
    rcases h with ⟨⟨hasCustodian, cuOff, o3⟩, s5, h5, h⟩
    obtain ⟨hs5, -, hflagC, hcaseC⟩ := cand_b019_takeOpt h5
    rw [hs5] at h
    rcases h with ⟨_, s6, hreq, h⟩
    obtain ⟨hreq, hs6⟩ := (require_ok_iff _ _ _ _ _).mp hreq
    rw [hs6] at h
    have ho3 : o3 = len := by
      have := hreq; simp only [beq_iff_eq] at this; exact this
    -- remaining loads are pure; view fields are the flag results
    have hex : ∃ unixTs epoch, view = ({ tag := tag, stake := p + 1, hasUnixTs := hasUnixTs, unixTs := unixTs, hasEpoch := hasEpoch, epoch := epoch, hasCustodian := hasCustodian, custodian := (if hasCustodian then p + cuOff else 0) } : ActionView) ∧ result = s := by
      cases hasUnixTs <;> cases hasEpoch <;>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, loadU64_ok_iff,
          pure_ok_iff] at h <;>
        rcases h with ⟨unixTs, s7, ⟨-, hs7⟩, ⟨epoch, s8, ⟨-, hs8⟩, ⟨hview, hr⟩⟩⟩ <;>
        exact ⟨unixTs, epoch, hview, by rw [hs8, hs7] at hr; exact hr⟩
    obtain ⟨unixTs, epoch, hview, hr⟩ := hex
    have htag2 : tag = 2 := beq_iff_eq.mp h2
    -- offsets from the three takeOpt cases
    have ho1 : o1 = 34 + (if hasUnixTs then 8 else 0) := by
      rcases hcaseU with ⟨hp, -, hn⟩ | ⟨hp, -, -, hn, -⟩ <;> simp [hp, hn]
    have ho2 : o2 = 35 + (if hasUnixTs then 8 else 0) + (if hasEpoch then 8 else 0) := by
      rcases hcaseE with ⟨hp, -, hn⟩ | ⟨hp, -, -, hn, -⟩ <;> simp only [hp, ↓reduceIte] <;> rw [hn, ho1] <;> cases hasUnixTs <;> rfl
    have ho3' : o3 = 36 + (if hasUnixTs then 8 else 0) + (if hasEpoch then 8 else 0) +
        (if hasCustodian then 32 else 0) := by
      rcases hcaseC with ⟨hp, -, hn⟩ | ⟨hp, -, -, hn, -⟩ <;> simp only [hp, ↓reduceIte] <;> rw [hn, ho2] <;> cases hasUnixTs <;> cases hasEpoch <;> rfl
    have hU : hasUnixTs = true ↔ s.readU8 (p + 33) = 1 := by
      rcases hcaseU with ⟨hp, hf, -⟩ | ⟨hp, hf, -, -, -⟩ <;> simp [hp, hf]
    have hE : hasEpoch = true ↔
        s.readU8 (p + (34 + (if hasUnixTs then 8 else 0))) = 1 := by
      rw [← ho1]
      rcases hcaseE with ⟨hp, hf, -⟩ | ⟨hp, hf, -, -, -⟩ <;> simp [hp, hf]
    have hC : hasCustodian = true ↔
        s.readU8 (p + (35 + (if hasUnixTs then 8 else 0) +
          (if hasEpoch then 8 else 0))) = 1 := by
      rw [← ho2]
      rcases hcaseC with ⟨hp, hf, -⟩ | ⟨hp, hf, -, -, -⟩ <;> simp [hp, hf]
    have hflagE' : s.readU8 (p + (34 + (if hasUnixTs then 8 else 0))) = 0 ∨
        s.readU8 (p + (34 + (if hasUnixTs then 8 else 0))) = 1 := by
      rw [← ho1]; exact hflagE
    have hflagC' : s.readU8 (p + (35 + (if hasUnixTs then 8 else 0) +
          (if hasEpoch then 8 else 0))) = 0 ∨
        s.readU8 (p + (35 + (if hasUnixTs then 8 else 0) +
          (if hasEpoch then 8 else 0))) = 1 := by
      rw [← ho2]; exact hflagC
    have hvU : view.hasUnixTs = hasUnixTs := by rw [hview]
    have hvE : view.hasEpoch = hasEpoch := by rw [hview]
    have hvC : view.hasCustodian = hasCustodian := by rw [hview]
    rw [hvU, hvE, hvC]
    refine ⟨hr, hlen, ?_, Or.inr (Or.inr (Or.inl ⟨?_, ?_, hflagU, ?_, hflagE', ?_,
      hflagC', ?_⟩))⟩
    · rw [hview]; simp [htag]
    · rw [hview]; simp [htag2]
    · rw [← ho3, ho3']
    · exact hU
    · exact hE
    · exact hC
  by_cases h3 : tag == Action.TAG_REPLACE_KEY
  · simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, bind_ok_iff,
      require_ok_iff, loadU8_ok_iff, pure_ok_iff] at h
    rcases h with ⟨_, s3, ⟨hreq, hs3⟩, ⟨index, s4, ⟨-, hs4⟩, ⟨hview, hr⟩⟩⟩
    rw [hs4, hs3] at hr
    have htag3 : tag = 3 := beq_iff_eq.mp h3
    have hlen899 : len = 899 := by
      have := hreq; simp only [beq_iff_eq] at this; exact this
    refine ⟨hr, hlen, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hlen899⟩)))⟩
    · rw [hview]; simp [htag]
    · rw [hview]; simp [htag3]
  by_cases h4 : tag == Action.TAG_SET_THRESHOLD
  · simp only [h0, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, bind_ok_iff,
      require_ok_iff, loadU8_ok_iff, pure_ok_iff] at h
    rcases h with ⟨_, s3, ⟨hreq, hs3⟩, ⟨threshold, s4, ⟨-, hs4⟩, ⟨hview, hr⟩⟩⟩
    rw [hs4, hs3] at hr
    have htag4 : tag = 4 := beq_iff_eq.mp h4
    have hlen2 : len = 2 := by
      have := hreq; simp only [beq_iff_eq] at this; exact this
    refine ⟨hr, hlen, ?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hlen2⟩)))⟩
    · rw [hview]; simp [htag]
    · rw [hview]; simp [htag4]
  · simp only [h0, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
      SolanaM.fail] at h
    cases h

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  have key : ∀ {b : Bool} {x : UInt8}, (x = 0 ∨ x = 1) → (b = true ↔ x = 1) →
      x = (if b then 1 else 0) := by
    intro b x hx hi
    cases b <;> simp_all
  obtain ⟨-, -, -, hcases⟩ := cand_b019_decode_ok h
  rcases hcases with ⟨ht, hl⟩ | ⟨ht, hl⟩ |
    ⟨ht, hl, hf1, hi1, hf2, hi2, hf3, hi3⟩ | ⟨ht, hl⟩ | ⟨ht, hl⟩
  · exact Or.inl ⟨ht, hl⟩
  · exact Or.inr (Or.inl ⟨ht, hl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ht, key hf1 hi1, by simpa [UInt64.add_assoc] using key hf2 hi2,
      by simpa [UInt64.add_assoc] using key hf3 hi3, hl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hl⟩)))
