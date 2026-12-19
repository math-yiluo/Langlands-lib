import Langlands.Endoscopy.Weighted.TameGrading
import Langlands.Endoscopy.Weighted.TameRootNonzero
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # Single-root stages of the framed tame field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable Henniart.Laumon IsLocalRing Polynomial

universe u v

section Valuation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance tameStageNormedField : NontriviallyNormedField F :=
  LocalGalois.localNormedField F
local instance tameStageUltrametric : IsUltrametricDist F :=
  LocalGalois.localNormedField_ultrametric F
local instance tameStageComplete : CompleteSpace F :=
  LocalGalois.localNormedField_complete F

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

private theorem addValuation_apply (x : Ω) :
    ν x = LocalField.negativeLogValue (LocalField.localLogScale F) (sepClosureValuation F x) :=
  rfl

/-- Integrality in the separable closure is nonnegativity of the normalized
additive valuation. -/
theorem mem_sepClosureIntegers_iff_addValuation (x : Ω) :
    x ∈ sepClosureIntegers F ↔ 0 ≤ ν x := by
  rw [Valuation.mem_valuationSubring_iff, addValuation_apply,
    ← LocalField.negativeLogValue_one (LocalField.localLogScale F),
    LocalField.negativeLogValue_le_iff (LocalField.localLogScale_pos F)]

/-- An integer of the separable closure has zero residue exactly when its
normalized additive valuation is positive. -/
theorem residue_eq_zero_iff_addValuation (x : sepClosureIntegers F) :
    residue (sepClosureIntegers F) x = 0 ↔ 0 < ν (x : Ω) := by
  rw [residue_eq_zero_iff, mem_maximalIdeal_iff_lt, addValuation_apply,
    ← LocalField.negativeLogValue_one (LocalField.localLogScale F),
    lt_iff_not_ge (a := LocalField.negativeLogValue _ 1),
    LocalField.negativeLogValue_le_iff (LocalField.localLogScale_pos F), not_le]

/-- Integrality in the maximal unramified extension is nonnegativity of the
normalized additive valuation. -/
theorem mem_fixedFieldIntegers_iff_addValuation (x : inertiaFixedField F) :
    x ∈ fixedFieldIntegers F ↔ 0 ≤ ν (x : Ω) :=
  mem_sepClosureIntegers_iff_addValuation (x : Ω)

/-- Every nonzero element of the maximal unramified extension has an integral
normalized value. -/
theorem exists_int_addValuation_of_mem_inertiaFixedField {x : Ω}
    (hx : x ∈ inertiaFixedField F) (h0 : x ≠ 0) :
    ∃ n : ℤ, ν x = ((n : ℝ) : WithTop ℝ) := by
  obtain ⟨a, ha⟩ := fixedFieldValuesFromBase F ⟨x, hx⟩
  have hxa : sepClosureValuation F x = sepClosureValuation F (algebraMap F Ω a) := by
    apply NNReal.eq
    rw [sepClosureValuation_apply, sepClosureValuation_apply, spectralNorm_extends]
    exact congrArg NNReal.toReal ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hxa
    exact h0 ((sepClosureValuation F).zero_iff.mp hxa)
  refine ⟨(Plancherel.fieldOrderUnits F (Units.mk0 a ha0)).toAdd, ?_⟩
  rw [addValuation_apply, hxa, ← addValuation_apply]
  exact LocalField.algebraicExtensionAddValuation_base_unit F Ω (Units.mk0 a ha0)

/-- The normalized value of an integral power. -/
theorem addValuation_zpow {x : Ω} {t : ℝ} (hx : ν x = (t : WithTop ℝ)) (n : ℤ) :
    ν (x ^ n) = (((n : ℝ) * t : ℝ) : WithTop ℝ) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  · rw [zpow_neg, zpow_natCast, AddValuation.map_inv, AddValuation.map_pow, hx,
      ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg, nsmul_eq_mul]
    rw [WithTop.coe_eq_coe]
    push_cast
    ring

/-- Comparison of `a / p` with zero for a divisor `p` of finite value `s`. -/
theorem nonneg_addValuation_div_iff {a p : Ω} {s : ℝ} (hp : ν p = (s : WithTop ℝ)) :
    0 ≤ ν (a / p) ↔ (s : WithTop ℝ) ≤ ν a := by
  rw [AddValuation.map_div, hp]
  rcases eq_or_ne (ν a) ⊤ with h | h
  · simp [h]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← ht, ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero,
      WithTop.coe_le_coe, WithTop.coe_le_coe, sub_nonneg]

/-- Strict comparison of `a / p` with zero for a divisor `p` of finite value `s`. -/
theorem pos_addValuation_div_iff {a p : Ω} {s : ℝ} (hp : ν p = (s : WithTop ℝ)) :
    0 < ν (a / p) ↔ (s : WithTop ℝ) < ν a := by
  rw [AddValuation.map_div, hp]
  rcases eq_or_ne (ν a) ⊤ with h | h
  · simp [h]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← ht, ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero,
      WithTop.coe_lt_coe, WithTop.coe_lt_coe, sub_pos]

/-- Values `n + i / e` with `0 ≤ i < e` determine `n` and `i`. -/
theorem eq_of_add_div_eq {e : ℕ} (he : 0 < e) {n m : ℤ} {i j : ℕ} (hi : i < e)
    (hj : j < e) (h : (n : ℝ) + i / e = m + j / e) : n = m ∧ i = j := by
  have he' : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have h2 : ((n * e + i : ℤ) : ℝ) = ((m * e + j : ℤ) : ℝ) := by
    have := congrArg (· * (e : ℝ)) h
    simp only [add_mul, div_mul_cancel₀ _ he'] at this
    push_cast
    exact this
  have h3 : n * (e : ℤ) + i = m * e + j := Int.cast_injective h2
  have h4 : (j : ℤ) - i = (n - m) * e := by rw [sub_mul]; omega
  have h5 : (j : ℤ) - i = 0 :=
    Int.eq_zero_of_abs_lt_dvd ⟨n - m, by rw [h4, mul_comm]⟩ (by rw [abs_lt]; constructor <;> omega)
  have hij : i = j := by omega
  have h6 : (n - m) * (e : ℤ) = 0 := by rw [← h4, h5]
  rcases mul_eq_zero.mp h6 with h7 | h7
  · exact ⟨by omega, hij⟩
  · omega

end Valuation

section Frame

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} (B : TameFrame A)

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- The chosen uniformizer has normalized value one in the separable closure. -/
theorem FieldFrame.addValuation_uniformizer (A : FieldFrame k F) :
    ν (algebraMap F Ω A.uniformizer) = ((1 : ℝ) : WithTop ℝ) := by
  have h := LocalField.algebraicExtensionAddValuation_base_of_ord_eq F Ω
    (x := A.uniformizer) (n := 1) (A.ord_uniformizer.trans WithTop.coe_one.symm)
  simpa using h

/-- The chosen `e`-th root of the uniformizer has normalized value `1 / e`. -/
theorem TameFrame.addValuation_root (e : TameIndex (ringChar k)) :
    ν (B.root e) = ((((e.val : ℝ))⁻¹ : ℝ) : WithTop ℝ) := by
  have h1 := congrArg ν (B.root_pow e)
  rw [AddValuation.map_pow, A.addValuation_uniformizer] at h1
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ((ν).ne_top_iff.mpr (B.root_ne_zero e))
  rw [← ht, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at h1
  rw [← ht, WithTop.coe_eq_coe]
  exact eq_inv_of_mul_eq_one_right h1

/-- A root of index dividing `m` lies in the stage of the root of index `m`. -/
theorem TameFrame.root_mem_adjoin_of_dvd {e m : TameIndex (ringChar k)} (h : e.val ∣ m.val) :
    B.root e ∈ IntermediateField.adjoin (inertiaFixedField F) {B.root m} := by
  rw [← B.compatible e m h]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

/-- Every element of the generated tame field lies in a single-root stage
`U⟮π_e⟯` over the maximal unramified extension `U`. -/
theorem TameFrame.exists_mem_adjoin_root {x : Ω} (hx : x ∈ B.tameField) :
    ∃ e : TameIndex (ringChar k),
      x ∈ IntermediateField.adjoin (inertiaFixedField F) {B.root e} := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  let one : TameIndex (ringChar k) := ⟨1, one_pos, fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)⟩
  have : Nonempty (TameIndex (ringChar k)) := ⟨one⟩
  obtain ⟨t, ht⟩ : ∃ t : TameIndex (ringChar k) → IntermediateField F Ω, t = fun e =>
      (IntermediateField.adjoin (inertiaFixedField F) {B.root e}).restrictScalars F :=
    ⟨_, rfl⟩
  have hmem : ∀ (e : TameIndex (ringChar k)) (y : Ω),
      y ∈ t e ↔ y ∈ IntermediateField.adjoin (inertiaFixedField F) {B.root e} := by
    intro e y
    rw [ht]
    exact IntermediateField.mem_restrictScalars F
  have hmono : ∀ e m : TameIndex (ringChar k), e.val ∣ m.val → t e ≤ t m := by
    intro e m h y hy
    rw [hmem] at hy ⊢
    exact (IntermediateField.adjoin_simple_le_iff.mpr (B.root_mem_adjoin_of_dvd h)) hy
  have hdir : Directed (· ≤ ·) t := by
    intro e m
    let em : TameIndex (ringChar k) := ⟨e.val * m.val, Nat.mul_pos e.2.1 m.2.1,
      fun h => (hp.dvd_mul.mp h).elim e.2.2 m.2.2⟩
    exact ⟨em, hmono e em (dvd_mul_right _ _), hmono m em (dvd_mul_left _ _)⟩
  have hle : B.tameField ≤ ⨆ e, t e := by
    refine sup_le ?_ ?_
    · intro y hy
      apply le_iSup t one
      rw [hmem]
      exact (IntermediateField.adjoin (inertiaFixedField F) {B.root one}).algebraMap_mem ⟨y, hy⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨e, rfl⟩
      apply le_iSup t e
      rw [hmem]
      exact IntermediateField.mem_adjoin_simple_self _ _
  have h := hle hx
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir, Set.mem_iUnion] at h
  obtain ⟨e, he⟩ := h
  exact ⟨e, (hmem e x).mp he⟩

/-- Every element of the stage `U⟮π_e⟯` is a combination of `1, π_e, …, π_e^(e-1)`
with coefficients in the maximal unramified extension. -/
theorem TameFrame.exists_sum_of_mem_adjoin_root (e : TameIndex (ringChar k)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin (inertiaFixedField F) {B.root e}) :
    ∃ c : ℕ → Ω, (∀ i, c i ∈ inertiaFixedField F) ∧
      x = ∑ i ∈ Finset.range e.val, c i * B.root e ^ i := by
  let π : inertiaFixedField F := algebraMap F (inertiaFixedField F) A.uniformizer
  let g : (inertiaFixedField F)[X] := X ^ e.val - C π
  have hg : g.Monic := monic_X_pow_sub_C π e.2.1.ne'
  have hgdeg : g.natDegree = e.val := natDegree_X_pow_sub_C
  have hroot : aeval (B.root e) g = 0 := by
    simp only [g, map_sub, map_pow, aeval_X, aeval_C, B.root_pow e, π]
    rw [sub_eq_zero]
    rfl
  have hint : IsIntegral (inertiaFixedField F) (B.root e) :=
    ⟨g, hg, by rwa [← aeval_def]⟩
  have hx' : x ∈ Algebra.adjoin (inertiaFixedField F) {B.root e} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨f, rfl⟩ := hx'
  refine ⟨fun i => ((f %ₘ g).coeff i : Ω), fun i => ((f %ₘ g).coeff i).2, ?_⟩
  have hg1 : g ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hgdeg
    exact e.2.1.ne' hgdeg.symm
  have hlt : (f %ₘ g).natDegree < e.val := hgdeg ▸ natDegree_modByMonic_lt f hg hg1
  change aeval (B.root e) f = _
  rw [← aeval_modByMonic_eq_self_of_root hroot, aeval_eq_sum_range' hlt]
  simp only [Algebra.smul_def]
  rfl

/-- In a combination of `1, π_e, …, π_e^(e-1)` with unramified coefficients the
values `v(c_i) + i / e` of the nonzero terms are distinct. The minimal one is the
value of the sum, and the remaining terms have larger value. -/
theorem TameFrame.exists_leading_sum (e : TameIndex (ringChar k)) (c : ℕ → Ω)
    (hc : ∀ i, c i ∈ inertiaFixedField F) (hne : ∃ i < e.val, c i ≠ 0) :
    ∃ j < e.val, c j ≠ 0 ∧ ∃ n : ℤ, ν (c j) = ((n : ℝ) : WithTop ℝ) ∧
      ν (∑ i ∈ Finset.range e.val, c i * B.root e ^ i) =
        (((n : ℝ) + j / e.val : ℝ) : WithTop ℝ) ∧
      ν (∑ i ∈ Finset.range e.val, c i * B.root e ^ i) <
        ν (∑ i ∈ Finset.range e.val, c i * B.root e ^ i - c j * B.root e ^ j) := by
  classical
  have hval : ∀ i, ∃ n : ℤ, c i ≠ 0 → ν (c i) = ((n : ℝ) : WithTop ℝ) := by
    intro i
    by_cases hi : c i = 0
    · exact ⟨0, fun h => (h hi).elim⟩
    · obtain ⟨n, hn⟩ := exists_int_addValuation_of_mem_inertiaFixedField (hc i) hi
      exact ⟨n, fun _ => hn⟩
  choose N hN using hval
  have hterm : ∀ i, c i ≠ 0 →
      ν (c i * B.root e ^ i) = (((N i : ℝ) + i / e.val : ℝ) : WithTop ℝ) := by
    intro i hi
    rw [AddValuation.map_mul, AddValuation.map_pow, hN i hi, B.addValuation_root,
      ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_eq_mul, div_eq_mul_inv]
  let S := (Finset.range e.val).filter (fun i => c i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hci⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hci⟩⟩
  obtain ⟨j, hjS, hjmin⟩ := S.exists_min_image (fun i => (N i : ℝ) + i / e.val) hS
  obtain ⟨hj, hcj⟩ := Finset.mem_filter.mp hjS
  have hj' := Finset.mem_range.mp hj
  have hrest : ν (c j * B.root e ^ j) <
      ν (∑ i ∈ (Finset.range e.val).erase j, c i * B.root e ^ i) := by
    rw [hterm j hcj]
    refine AddValuation.map_lt_sum _ WithTop.coe_ne_top ?_
    intro i hi
    obtain ⟨hij, hi⟩ := Finset.mem_erase.mp hi
    by_cases hci : c i = 0
    · rw [hci, zero_mul, AddValuation.map_zero]
      exact WithTop.coe_lt_top _
    · rw [hterm i hci, WithTop.coe_lt_coe]
      refine lt_of_le_of_ne (hjmin i (Finset.mem_filter.mpr ⟨hi, hci⟩)) (fun h => hij ?_)
      exact (eq_of_add_div_eq e.2.1 (Finset.mem_range.mp hi) hj' h.symm).2
  have hsum := Finset.add_sum_erase (Finset.range e.val) (fun i => c i * B.root e ^ i) hj
  have hv : ν (∑ i ∈ Finset.range e.val, c i * B.root e ^ i) = ν (c j * B.root e ^ j) := by
    rw [← hsum]
    exact AddValuation.map_add_eq_of_lt_left _ hrest
  refine ⟨j, hj', hcj, N j, hN j hcj, hv.trans (hterm j hcj), ?_⟩
  rw [hv, ← hsum, add_sub_cancel_left]
  exact hrest

/-- Linear independence of `1, π_e, …, π_e^(e-1)` over the maximal unramified
extension. -/
theorem TameFrame.coeff_eq_zero_of_sum_eq_zero (e : TameIndex (ringChar k)) (c : ℕ → Ω)
    (hc : ∀ i, c i ∈ inertiaFixedField F)
    (h : ∑ i ∈ Finset.range e.val, c i * B.root e ^ i = 0) :
    ∀ i < e.val, c i = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨j, -, -, n, -, hv, -⟩ := B.exists_leading_sum e c hc hne
  rw [h, AddValuation.map_zero] at hv
  exact WithTop.top_ne_coe hv

/-- Leading term of a nonzero element of the generated tame field: a single
unramified multiple of a power `π_e^j`, `j < e`, whose difference from the
element has larger value. -/
theorem TameFrame.exists_leading {x : Ω} (hx : x ∈ B.tameField) (h0 : x ≠ 0) :
    ∃ (e : TameIndex (ringChar k)) (j : ℕ) (c : Ω), c ∈ inertiaFixedField F ∧ j < e.val ∧
      ∃ n : ℤ, ν c = ((n : ℝ) : WithTop ℝ) ∧
        ν x = (((n : ℝ) + j / e.val : ℝ) : WithTop ℝ) ∧ ν x < ν (x - c * B.root e ^ j) := by
  obtain ⟨e, he⟩ := B.exists_mem_adjoin_root hx
  obtain ⟨c, hc, rfl⟩ := B.exists_sum_of_mem_adjoin_root e he
  have hne : ∃ i < e.val, c i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (Finset.sum_eq_zero fun i hi => by rw [hall i (Finset.mem_range.mp hi), zero_mul])
  obtain ⟨j, hj, -, n, hn, hv, hlt⟩ := B.exists_leading_sum e c hc hne
  exact ⟨e, j, c j, hc j, hj, n, hn, hv, hlt⟩

/-- Every nonzero element of the generated tame field has a rational value whose
denominator is prime to the residue characteristic. -/
theorem TameFrame.exists_rat_addValuation {x : Ω} (hx : x ∈ B.tameField) (h0 : x ≠ 0) :
    ∃ q : ℚ, ν x = ((q : ℝ) : WithTop ℝ) ∧ ¬ ringChar k ∣ q.den := by
  obtain ⟨e, j, c, -, -, n, -, hv, -⟩ := B.exists_leading hx h0
  have he : (e.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr e.2.1.ne'
  refine ⟨Rat.divInt (n * e.val + j) e.val, ?_, ?_⟩
  · rw [hv, WithTop.coe_eq_coe, Rat.divInt_eq_div]
    push_cast
    field_simp
  · intro hd
    apply e.2.2
    exact Int.natCast_dvd_natCast.mp
      ((Int.natCast_dvd_natCast.mpr hd).trans (Rat.den_dvd (n * e.val + j) e.val))

/-- An element of value zero of the generated tame field is congruent, modulo
elements of positive value, to an unramified element of value zero. -/
theorem TameFrame.exists_unramified_of_addValuation_eq_zero {y : Ω} (hy : y ∈ B.tameField)
    (h : ν y = 0) : ∃ c : Ω, c ∈ inertiaFixedField F ∧ ν c = 0 ∧ 0 < ν (y - c) := by
  have h0 : y ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_zero h
  obtain ⟨e, j, c, hc, hj, n, hn, hv, hlt⟩ := B.exists_leading hy h0
  rw [h] at hv hlt
  have h1 : ((0 : ℤ) : ℝ) + ((0 : ℕ) : ℝ) / e.val = n + j / e.val := by
    have := WithTop.coe_eq_coe.mp (WithTop.coe_zero.trans hv)
    simpa using this
  obtain ⟨hn0, hj0⟩ := eq_of_add_div_eq e.2.1 e.2.1 hj h1
  subst hn0 hj0
  refine ⟨c, hc, ?_, ?_⟩
  · rw [hn]
    simp
  · simpa using hlt

/-- Teichmüller representatives: every nonzero residue of the maximal unramified
extension lifts to a root of unity of order `q ^ m - 1` there. -/
theorem TameFrame.exists_teichmuller (z : AlgebraicClosure k) (hz : z ≠ 0) :
    ∃ t : fixedFieldIntegers F, B.residue (IsLocalRing.residue (fixedFieldIntegers F) t) = z ∧
      ∃ m : ℕ, 0 < m ∧ t ^ (Nat.card k ^ m - 1) = 1 := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  have hcard : Nat.card (ResidueField (LocalGalois.baseIntegers F)) = Nat.card k :=
    (Nat.card_congr (LocalGalois.localResidueEquiv F).toEquiv).trans A.card
  obtain ⟨d, hd, hzd⟩ := exists_pow_card_pow_sub_one_eq_one
    (Algebra.IsIntegral.isIntegral (R := k) z) hz
  obtain ⟨ζ, hζ⟩ := exists_teich F hd
  have hU := mem_inertiaFixedField_of_pow_eq_one F hd ζ hζ.pow_eq_one
  have hres := isPrimitiveRoot_residue F hd hζ
  rw [hcard] at hζ hres
  let w : fixedFieldIntegers F := ⟨⟨(ζ : Ω), hU⟩, ζ.2⟩
  have hw : w ^ (Nat.card k ^ d - 1) = 1 :=
    Subtype.ext (Subtype.ext (coe_pow_eq_one F hζ.pow_eq_one))
  have hwres : IsPrimitiveRoot (IsLocalRing.residue _ w) (Nat.card k ^ d - 1) := by
    refine IsPrimitiveRoot.of_map_of_injective (f := fixedFieldResidueInclusion F) ?_
      (fixedFieldResidueInclusion F).injective
    rw [fixedFieldResidueInclusion_residue]
    exact hres
  have hN : NeZero (Nat.card k ^ d - 1) := ⟨by rw [← hcard]; exact teichOrder_ne_zero F hd⟩
  have hy : (B.residue.symm z) ^ (Nat.card k ^ d - 1) = 1 := by
    apply B.residue.injective
    rw [map_pow, B.residue.apply_symm_apply, hzd, map_one]
  obtain ⟨i, -, hi⟩ := hwres.eq_pow_of_pow_eq_one hy
  refine ⟨w ^ i, ?_, d, hd, ?_⟩
  · rw [map_pow, hi, B.residue.apply_symm_apply]
  · rw [← pow_mul, mul_comm, pow_mul, hw, one_pow]

end Frame

end Langlands.Endoscopy.Weighted
