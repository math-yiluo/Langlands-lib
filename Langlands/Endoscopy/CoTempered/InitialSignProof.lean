import Langlands.Endoscopy.CoTempered.InitialSign

/-! # Proof of the initial sign comparison

Multiply one factor `-1` for each matching block of length at least two through
a given cutoff. This product relates the character at that cutoff to the first
value of the chain, even when the block of length one has higher multiplicity.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe u v w
variable {W : Type u} [DecidableEq W]

/-- The sign for a block of the other type, including the empty product. -/
theorem initialSign_other (φ₀ : Multiset (W × ℕ)) (b : W) (n : ℕ)
    (h : ∀ d, (b, d) ∈ φ₀ → ¬(Even d ↔ Even n)) : initialSign φ₀ b n = 1 := by
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨⟨c,d⟩, hm, rfl⟩ := Multiset.mem_map.mp hx
  by_cases he : c = b
  · subst c
    have hn : ¬(Even n ↔ Even d) := fun e => h d hm e.symm
    simp [blockSign, hn]
  · simp [he]

namespace Setting
variable {S : DerivativeSystem.{u,v} W} (T : Setting.{u,v,w} S)

/-- The predecessor relation of Lemma 7.2.2(1) from vanishing of a full derivative. -/
theorem initial_predecessor (hS : S.Criterion) (hB : T.initialBlocks)
    (c : W) (d : ℕ) (hd : 2 < d) (hm : (c,d) ∈ T.φ₀) :
    (c,d-2) ∈ T.φ₀ ∧ T.p₀ c d = -T.p₀ c (d-2) := by
  have h := (hS.deriv_eq_none_iff T.σ₀ c d hd.le (T.param₀.symm ▸ hm)).mp (hB c d hd.le hm).2
  rw [T.param₀] at h
  obtain ⟨_, hp, hne⟩ := h.resolve_right (fun he => hd.ne' he.1)
  have hs := hS.gen_sq T.σ₀ c d (T.param₀.symm ▸ hm)
  have hs' := hS.gen_sq T.σ₀ c (d-2) (T.param₀.symm ▸ hp)
  have he := (sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hs'.symm)).resolve_left hne
  have hpar : Even d ↔ Even (d-2) := by simp only [Nat.even_iff]; omega
  refine ⟨hp, ?_⟩
  rw [T.pairing₀ c d hm, T.pairing₀ c (d-2) hp, he, mul_neg]
  simp only [correction, hpar]

/-- The initial value in the even chain. -/
theorem initial_two (hS : S.Criterion) (hB : T.initialBlocks)
    (c : W) (hm : (c,2) ∈ T.φ₀) : T.p₀ c 2 = -1 := by
  have h := (hS.deriv_eq_none_iff T.σ₀ c 2 le_rfl (T.param₀.symm ▸ hm)).mp (hB c 2 le_rfl hm).2
  have he := (h.resolve_left (fun h => (by omega : ¬3 ≤ 2) h.1)).2
  rw [T.pairing₀ c 2 hm, he]
  simp [correction]

/-- The contribution of one occurrence to the product up to `k`. -/
private def throughTerm (k : ℕ) (x : W × ℕ) : ℂ :=
  if x.1 = T.b ∧ 2 ≤ x.2 ∧ x.2 ≤ k then -1 else 1

private def through (k : ℕ) : ℂ := (T.φ₀.map (T.throughTerm k)).prod

private theorem through_one {k : ℕ} (h : ∀ d, (T.b,d) ∈ T.φ₀ → 2 ≤ d → k < d) :
    T.through k = 1 := by
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨⟨c,d⟩, hm, rfl⟩ := Multiset.mem_map.mp hx
  unfold throughTerm
  rw [ite_eq_right]
  rintro ⟨rfl, hd, hk⟩
  exact (h d hm hd).not_ge hk

private theorem through_gap {l k : ℕ} (hlk : l ≤ k)
    (h : ∀ d, (T.b,d) ∈ T.φ₀ → d ≤ k → d ≤ l) : T.through k = T.through l := by
  unfold through
  congr 1
  apply Multiset.map_congr rfl
  rintro ⟨c,d⟩ hm
  by_cases he : c = T.b
  · subst c
    simp only [throughTerm, show d ≤ k ↔ d ≤ l from ⟨h d hm, (·.trans hlk)⟩]
  · simp [throughTerm, he]

private theorem through_step (hB : T.initialBlocks) {d : ℕ} (hd : 2 ≤ d)
    (hm : (T.b,d) ∈ T.φ₀) : T.through d = -T.through (d - 2) := by
  let f : W × ℕ → ℂ := fun x => if x = (T.b,d) then -1 else 1
  have hc : T.φ₀.count (T.b,d) = 1 :=
    le_antisymm (hB T.b d hd hm).1 (Multiset.count_pos.mpr hm)
  have hf : (T.φ₀.map f).prod = -1 := by
    rw [Multiset.prod_map_eq_pow_single (T.b,d) (fun x hx _ => ite_eq_right hx), hc, pow_one]
    exact ite_eq_left rfl
  have he : T.φ₀.map (T.throughTerm d) =
      T.φ₀.map (fun x => f x * T.throughTerm (d - 2) x) := by
    apply Multiset.map_congr rfl
    rintro ⟨c,e⟩ hmem
    by_cases hcb : c = T.b
    · subst c
      have hp := (T.parity e hmem).trans (T.parity d hm).symm
      simp only [Nat.even_iff] at hp
      by_cases hed : e = d
      · subst e
        simp [throughTerm, f, hd, show ¬d ≤ d - 2 by omega]
      · simp [throughTerm, f, hed, show e ≤ d ↔ e ≤ d - 2 by omega]
    · simp [throughTerm, f, hcb]
  unfold through
  rw [he, Multiset.prod_map_mul, hf, neg_one_mul]

omit [DecidableEq W] in
private theorem top_mem : (T.b, T.initialTop) ∈ T.φ :=
  mem_lengths.mp (Finset.max'_mem _ _)

omit [DecidableEq W] in
private theorem le_top {d : ℕ} (hd : (T.b,d) ∈ T.φ) : d ≤ T.initialTop :=
  Finset.le_max' _ _ (mem_lengths.mpr hd)

omit [DecidableEq W] in
private theorem pairing_restrict (π : T.Summand) {d : ℕ} (hd : (T.b,d) ∈ T.φ₀) :
    T.p π T.b d = T.p₀ T.b d := by
  rw [T.pairing π T.b d (T.mem_φ.mpr (Or.inl hd)), T.pairing₀ T.b d hd,
    T.restrict π T.b d hd]
  simp only [correction, baseCount_add_pair, pow_add, neg_one_sq, mul_one]

/-- The base point is the actual length one whenever present and the top of the
full parameter otherwise. Only used in the odd case. -/
private def start : ℕ := if (T.b,1) ∈ T.φ₀ then 1 else T.initialTop

private def origin (π : T.Summand) : ℂ :=
  if Even T.n then 1 else T.p π T.b T.start

private theorem at_length (hS : S.Criterion) (hB : T.initialBlocks) (π : T.Summand)
    (d : ℕ) (hd : (T.b,d) ∈ T.φ₀) : T.p₀ T.b d = T.through d * T.origin π := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hpos : 0 < d := T.len_pos _ hd
    rcases lt_trichotomy d 2 with h | rfl | h
    · obtain rfl : d = 1 := by omega
      have hn : ¬Even T.n := fun he => Nat.not_even_one ((T.parity 1 hd).mpr he)
      rw [T.through_one (k := 1) (by intros; omega), one_mul, origin, ite_eq_right hn,
        start, ite_eq_left hd, T.pairing_restrict π hd]
    · have hn : Even T.n := (T.parity 2 hd).mp even_two
      rw [T.initial_two hS hB _ hd, T.through_step hB le_rfl hd,
        T.through_one (k := 2-2) (by intros; omega), origin, ite_eq_left hn, mul_one]
    · obtain ⟨hp, he⟩ := T.initial_predecessor hS hB _ _ h hd
      rw [he, ih (d-2) (by omega) hp, T.through_step hB h.le hd, neg_mul]

/-- If the upper interval is nonempty it starts exactly at `n`. -/
private theorem at_cutoff (hS : S.Criterion) (hB : T.initialBlocks)
    (hu : ∃ d, (T.b,d) ∈ T.φ₀ ∧ T.n ≤ d) : (T.b,T.n) ∈ T.φ₀ := by
  obtain ⟨hd, hn, hmin⟩ := upperNeighbor_spec (upperLengths_nonempty_iff.mpr hu)
  generalize upperNeighbor T.φ₀ T.b T.n = d at hd hn hmin
  have hp := T.parity d hd
  simp only [Nat.even_iff] at hp
  have hnpos := T.n_pos
  by_cases he : d = T.n
  · rwa [← he]
  obtain ⟨hm, _⟩ := T.initial_predecessor hS hB _ _ (by omega) hd
  have := hmin (d-2) hm (by omega)
  omega

private theorem ambient (hS : S.Criterion) (hI : T.Inputs) (hB : T.initialBlocks)
    (π : T.Summand) (hπ : T.IsHNT π) : T.p π T.b T.n = T.through T.n * T.origin π := by
  by_cases hu : ∃ d, (T.b,d) ∈ T.φ₀ ∧ T.n ≤ d
  · have hm := T.at_cutoff hS hB hu
    rw [T.pairing_restrict π hm, T.at_length hS hB π _ hm]
  have hlt : ∀ d, (T.b,d) ∈ T.φ₀ → d < T.n := fun d hd =>
    lt_of_not_ge fun h => hu ⟨d,hd,h⟩
  by_cases hl : ∃ d, (T.b,d) ∈ T.φ₀ ∧ d < T.n
  · obtain ⟨hm, hk, hmax⟩ := lowerNeighbor_spec (lowerLengths_nonempty_iff.mpr hl)
    change (T.b,T.dLow) ∈ T.φ₀ at hm
    change T.dLow < T.n at hk
    have hp : 0 < T.dLow := T.len_pos _ hm
    rw [lower_sign hS T hI π hπ hu (Or.inl hl), formalValue, ite_eq_right hp.ne',
      T.at_length hS hB π _ hm, T.through_gap hk.le (fun d hd _ => hmax d hd (hlt d hd))]
  have hnone : ∀ d, (T.b,d) ∉ T.φ₀ := fun d hd => hl ⟨d,hd,hlt d hd⟩
  rw [T.through_one (fun d hd _ => (hnone d hd).elim), one_mul, origin]
  split_ifs with hn
  · have hzero : T.dLow = 0 := by
      have : ¬(lowerLengths T.φ₀ T.b T.n).Nonempty := mt lowerLengths_nonempty_iff.mp hl
      simp [dLow, lowerNeighbor, this]
    rw [lower_sign hS T hI π hπ hu (Or.inr hn), hzero]
    simp [formalValue]
  · have htop := snd_eq_of_pair_eq ((T.mem_φ.mp T.top_mem).resolve_left (hnone _))
    rw [start, ite_eq_right (hnone _), htop]

private theorem top_pairing (hS : S.Criterion) (hI : T.Inputs) (hB : T.initialBlocks)
    (π : T.Summand) (hπ : T.IsHNT π) :
    T.p π T.b T.initialTop = T.through T.initialTop * T.origin π := by
  rcases T.mem_φ.mp T.top_mem with h | h
  · rw [T.pairing_restrict π h, T.at_length hS hB π _ h]
  · rw [snd_eq_of_pair_eq h, T.ambient hS hI hB π hπ]

open scoped Classical in
private theorem baseCount_cons {X : Type*} (φ : Multiset (X × ℕ)) (b c : X) (d : ℕ) :
    baseCount ((c,d) ::ₘ φ) b = baseCount φ b + if b = c then 1 else 0 := by
  simp only [baseCount, Multiset.map_cons, Multiset.count_cons]

/-- The multiplicity in Lemma 7.1.2 counts all lengths. Multiplying by one
minus sign for every length above one leaves the length-one count alone. -/
private theorem remove_long (φ : Multiset (W × ℕ))
    (hb : ∀ d, (T.b,d) ∈ φ → 0 < d ∧ d ≤ T.initialTop) :
    (φ.map (T.throughTerm T.initialTop)).prod * (-1 : ℂ) ^ baseCount φ T.b =
      (-1 : ℂ) ^ φ.count (T.b,1) := by
  induction φ using Multiset.induction_on with
  | empty => simp [baseCount]
  | cons x φ ih =>
    obtain ⟨c,d⟩ := x
    have hp := ih (fun d hd => hb d (Multiset.mem_cons_of_mem hd))
    rw [Multiset.map_cons, Multiset.prod_cons, baseCount_cons, Multiset.count_cons]
    by_cases he : c = T.b
    · subst c
      obtain ⟨hpos, hle⟩ := hb d (Multiset.mem_cons_self _ _)
      by_cases hd : d = 1
      · subst d
        simp [throughTerm, pow_succ, hp]
      · simp [throughTerm, show 2 ≤ d by omega, hle, Ne.symm hd, pow_succ, hp]
    · simp [throughTerm, he, Ne.symm he, hp]

private theorem residual_eq (hn : ¬Even T.n) (π : T.Summand) :
    T.initialResidual π = T.through T.initialTop * T.origin π := by
  have hs : (T.b,T.start) ∈ T.φ := by
    unfold start
    split_ifs with hm
    · exact T.mem_φ.mpr (Or.inl hm)
    · exact T.top_mem
  have ho : ¬Even T.start := by
    rcases T.mem_φ.mp hs with hm | he
    · exact mt (T.parity _ hm).mp hn
    · rwa [snd_eq_of_pair_eq he]
  have he : T.initialResidual π = -(-1 : ℂ) ^ (T.φ₀.count (T.b, 1) + 2) *
      S.gen (T.dual π) T.b T.start := by
    unfold initialResidual start
    split_ifs <;> rfl
  have hc := T.remove_long T.φ₀ (fun d hd => ⟨T.len_pos _ hd, T.le_top (T.mem_φ.mpr (Or.inl hd))⟩)
  rw [he, origin, ite_eq_right hn, T.pairing π T.b T.start hs, correction, ite_eq_right ho,
    baseCount_add_pair, pow_add, pow_add, neg_one_sq, mul_one, mul_one, ← mul_assoc, mul_neg]
  unfold through
  rw [hc]

/-- Lemma 7.2.2(3) uses the top in the full parameter.
This also covers the case where the residual parameter has no matching block. -/
theorem initialResidual_top (hS : S.Criterion) (hI : T.Inputs) (hB : T.initialBlocks)
    (π : T.Summand) (hπ : T.IsHNT π) (hn : ¬Even T.n) :
    T.initialResidual π = T.p π T.b T.initialTop := by
  rw [T.residual_eq hn π, T.top_pairing hS hI hB π hπ]

omit [DecidableEq W] in
private theorem pairing_ne_zero (hS : S.Criterion) (π : T.Summand) {d : ℕ}
    (hd : (T.b,d) ∈ T.φ) : T.p π T.b d ≠ 0 := by
  have hg := hS.gen_sq (T.dual π) T.b d ((T.mem_param π).mpr (T.mem_φ.mp hd))
  rw [T.pairing π T.b d hd]
  apply mul_ne_zero
  · unfold correction
    split_ifs <;> simp
  · exact fun h => by simp [h] at hg

private theorem even_sign (hn : Even T.n) : initialSign T.φ₀ T.b T.n = T.through T.n := by
  unfold initialSign through
  congr 1
  apply Multiset.map_congr rfl
  rintro ⟨c,d⟩ hm
  by_cases he : c = T.b
  · subst c
    have hd := (T.parity d hm).mpr hn
    have hp : 0 < d := T.len_pos _ hm
    have hd2 : 2 ≤ d := by rw [Nat.even_iff] at hd; omega
    simp [throughTerm, blockSign, hn, hd, hd2]
  · simp [throughTerm, he]

private theorem odd_sign (hn : ¬Even T.n) :
    initialSign T.φ₀ T.b T.n * T.through T.initialTop = T.through T.n := by
  unfold initialSign through
  rw [← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  rintro ⟨c,d⟩ hm
  by_cases he : c = T.b
  · subst c
    have hd := mt (T.parity d hm).mp hn
    have ht := T.le_top (T.mem_φ.mpr (Or.inl hm))
    rcases le_or_gt d T.n with h | h
    · simp [throughTerm, blockSign, hn, hd, ht, h, h.not_gt]
    · have hp := T.n_pos
      simp [throughTerm, blockSign, hn, hd, ht, h, h.not_ge, show 2 ≤ d by omega]
  · simp [throughTerm, he]

/-- The even and odd character expressions for the product on p. 128. -/
theorem initialSign_eq (hS : S.Criterion) (hI : T.Inputs) (hB : T.initialBlocks)
    (π : T.Summand) (hπ : T.IsHNT π) :
    initialSign T.φ₀ T.b T.n =
      if Even T.n then T.p π T.b T.n else T.p π T.b T.n / T.initialResidual π := by
  split_ifs with hn
  · rw [T.even_sign hn, T.ambient hS hI hB π hπ, origin, ite_eq_left hn, mul_one]
  · have hne : T.initialResidual π ≠ 0 := by
      rw [T.initialResidual_top hS hI hB π hπ hn]
      exact T.pairing_ne_zero hS π T.top_mem
    rw [eq_div_iff hne, T.residual_eq hn π, ← mul_assoc, T.odd_sign hn, T.ambient hS hI hB π hπ]

end Setting

theorem initialSignComparison : InitialSignStatement.{u,v,w} := by
  intro W inst
  refine ⟨initialSign_other, ?_⟩
  intro S hS T hI hB
  exact ⟨T.initial_predecessor hS hB, T.initial_two hS hB, fun π hπ =>
    ⟨T.initialResidual_top hS hI hB π hπ, T.initialSign_eq hS hI hB π hπ⟩⟩

open _root_.Langlands.Endoscopy.LocalFactor

/-- Apply the one-block continuation over a multiset without discarding multiplicity. -/
theorem initialSign_extension (hZ : InitialZetaStatement) (φ₀ : Multiset (W × ℕ)) (b : W)
    (n : ℕ) (q : ℝ) (X : W → Multiset ℂ) (hn : 0 < n) (hq : 1 < q)
    (hX : ∀ x ∈ φ₀, 0 < x.2 ∧ (∀ z ∈ X x.1, ‖z‖ = 1) ∧ (X x.1).map (·⁻¹) = X x.1 ∧
      (X x.1).count 1 = if x.1 = b then 1 else 0) :
    ExtendsAtZero (fun s => (φ₀.map fun x => zetaBlock q (X x.1) n x.2 s).prod)
      (initialSign φ₀ b n) := by
  induction φ₀ using Multiset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, analyticAt_const, by simp [initialSign], by simp⟩
  | cons x φ ih =>
    obtain ⟨hd, hu, hi, hc⟩ := hX x (Multiset.mem_cons_self _ _)
    obtain ⟨g, hg, hg0, eg⟩ := hZ.2 q (X x.1) n x.2 hq hu hi hn hd
    obtain ⟨f, hf, hf0, ef⟩ := ih (fun y hy => hX y (Multiset.mem_cons_of_mem hy))
    refine ⟨fun s => g s * f s, hg.mul hf, ?_, ?_⟩
    · change g 0 * f 0 = _
      rw [hg0, hf0, hc]
      by_cases h : x.1 = b <;> simp [initialSign, h]
    · filter_upwards [eg, ef] with s hs hs'
      simp only [Multiset.map_cons, Multiset.prod_cons, hs, hs']

/-- A chain with a repeated length-one block. The exchanged length is present,
and the longer block contributes the minus sign to the quotient. -/
theorem initialSign_three (b : W) :
    initialSign {(b,1), (b,1), (b,3), (b,5)} b 3 = -1 := by
  norm_num [initialSign, blockSign, Nat.even_iff]

/-- A worked specialization with one trivial spectral class per occurrence. -/
theorem initialZeta_three (hZ : InitialZetaStatement) (q : ℝ) (hq : 1 < q) :
    ExtendsAtZero (fun s => zetaBlock q {1} 3 1 s * (zetaBlock q {1} 3 1 s *
      (zetaBlock q {1} 3 3 s * zetaBlock q {1} 3 5 s))) (-1) := by
  have h := initialSign_extension hZ {((),1), ((),1), ((),3), ((),5)} () 3 q
    (fun _ => {1}) (by decide) hq (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp)
  rw [initialSign_three] at h
  simpa using h

namespace Setting
variable {S : DerivativeSystem.{u,v} W} (T : Setting.{u,v,w} S)

/-- Convert the multiplicity and generator formula at the intermediate
tempered member in Lemma 7.2.2(3) to the residual factor. -/
theorem initialResidual_of_intermediate (π : T.Summand) (σ' : S.Rep) (τ : ℂ)
    (hparam : S.param σ' = T.φ₀ + Multiset.replicate 2 (T.b, 1))
    (h1 : (T.b, 1) ∈ T.φ₀ → S.gen σ' T.b 1 = S.gen (T.dual π) T.b 1)
    (h0 : (T.b, 1) ∉ T.φ₀ → S.gen σ' T.b 1 = S.gen (T.dual π) T.b T.initialTop)
    (hτ : τ = if Even ((S.param σ').count (T.b, 1)) then -S.gen σ' T.b 1 else S.gen σ' T.b 1) :
    τ = T.initialResidual π := by
  rw [hτ, hparam, Multiset.count_add, Multiset.count_replicate_self, initialResidual]
  have hgen : S.gen σ' T.b 1 = if (T.b, 1) ∈ T.φ₀ then S.gen (T.dual π) T.b 1
      else S.gen (T.dual π) T.b T.initialTop := by
    split
    · exact h1 ‹_›
    · exact h0 ‹_›
  rw [← hgen]
  split
  next h => rw [h.neg_one_pow, neg_one_mul]
  next h => rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, neg_neg, one_mul]

/-- At lengths `1,1,3,5` and `n = 3`, the ambient value equals the tempered
length-one value while the residual value is its negative. -/
theorem initial_three (hS : S.Criterion) (hI : T.Inputs) (hB : T.initialBlocks)
    (π : T.Summand) (hπ : T.IsHNT π) (hn : T.n = 3)
    (hφ : T.φ₀ = {(T.b,1), (T.b,1), (T.b,3), (T.b,5)}) :
    T.p π T.b T.n = S.gen T.σ₀ T.b 1 ∧ T.initialResidual π = -S.gen T.σ₀ T.b 1 ∧
    T.p π T.b T.n / T.initialResidual π = -1 := by
  have hm : (T.b,1) ∈ T.φ₀ := by simp [hφ]
  have hr : T.initialResidual π = -S.gen T.σ₀ T.b 1 := by
    rw [initialResidual, ite_eq_left hm, T.restrict π _ _ hm, hφ]
    norm_num [Multiset.count_cons]
  have hq : T.p π T.b T.n / T.initialResidual π = -1 := by
    have ho : ¬Even T.n := by norm_num [hn, Nat.even_iff]
    have h := T.initialSign_eq hS hI hB π hπ
    rw [ite_eq_right ho] at h
    rw [← h, hφ, hn, initialSign_three]
  have hne : T.initialResidual π ≠ 0 := by
    intro h
    simp [h] at hq
  refine ⟨?_, hr, hq⟩
  rw [(div_eq_iff hne).mp hq, hr, neg_one_mul, neg_neg]

end Setting
end Langlands.Endoscopy.CoTempered
