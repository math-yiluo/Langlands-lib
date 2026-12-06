import Langlands.Group.GL.ComplexSphericalRankOne

/-! # Evaluation of the complex rank-one spherical integral -/

noncomputable section

open MeasureTheory Matrix Set
open scoped NNReal ENNReal

namespace Langlands.GeneralLinear.ComplexSpherical

open Iwasawa
open PositiveSpherical (residueUnit ne_of_succ permutation_mem_maximalCompact
  transvectionUnit_mem_maximalCompact residueAbsoluteNNReal_pow_inv
  isUniformizingElement_of_ord_eq_one)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {π : Fˣ} (hπ : FML.ord F (π : F) = 1)

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology

/-- The scalar contributed by one root when the integer ring has Haar volume one. -/
def gindikinKarpelevichFactor (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (z : ℂ) : ℂ :=
  (1 - (((residueUnit F : ℝ≥0) : ℝ) : ℂ)⁻¹ * z) / (1 - z)

variable [MeasurableSpace F] [BorelSpace F]
  {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

include hk in
/-- The value at the identity of the complex spherical intertwining integral for a
simple reflection, with arbitrary additive Haar measure. -/
theorem intertwining_simpleReflection_at_one (μF : Measure F) [μF.IsAddHaarMeasure]
    {χ : ExponentCharacter m} (hχ : ‖(rootValue F χ k k' : ℂ)‖ < 1) :
    intertwining μF (simpleReflection k k') (spherical hπ χ) 1 =
      (μF.real ((ValuativeRel.valuation F).integer : Set F) : ℂ) *
        gindikinKarpelevichFactor F (rootValue F χ k k' : ℂ) := by
  let v := ValuativeRel.valuation F
  let O : Set F := (v.integer : Set F)
  let B (n : ℕ) : Set F := (fun c : F => (π : F) ^ n * c) ⁻¹' O
  let S (n : ℕ) : Set F := B (n + 1) \ B n
  let s := simpleReflection k k'
  let f (c : F) : ℂ := spherical hπ χ ((permutation (m + 1) F s)⁻¹ *
    PositiveSpherical.transvectionUnit k k' (ne_of_succ hk) c)
  let q : ℂ := ((residueUnit F : ℝ≥0) : ℝ)
  let x : ℂ := χ (Multiplicative.ofAdd (Pi.single k 1 - Pi.single k' 1))
  let z : ℂ := rootValue F χ k k'
  have hq : q ≠ 0 := by
    change (((residueUnit F : ℝ≥0) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (residueUnit F).ne_zero
  have hz : z = x * q := by
    have he : (k'.val : ℤ) - (k.val : ℤ) = 1 := by omega
    simp only [z, x, q, rootValue, he, zpow_one, Units.val_mul, coe_positiveUnitsToComplex]
  have hO : MeasurableSet O := (Valuation.isOpen_integer (v := v)).measurableSet
  have hOfin : μF O < ⊤ := (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_lt_top
  have hB0 : B 0 = O := by simp [B]
  have hmeas (n : ℕ) : Measurable fun c : F => (π : F) ^ n * c :=
    (continuous_const.mul continuous_id).measurable
  have hB (n : ℕ) : MeasurableSet (B n) := hO.preimage (hmeas n)
  have hS (n : ℕ) : MeasurableSet (S n) := (hB (n + 1)).diff (hB n)
  have hBmass (n : ℕ) :
      μF (B n) = (((residueUnit F : ℝ≥0) : ℝ≥0∞) ^ n) * μF O := by
    change μF ((fun c : F => (π : F) ^ n * c) ⁻¹' O) = _
    rw [← Measure.map_apply (hmeas n) hO,
      BaseChange.map_mul_residueAbsolute F μF _ (pow_ne_zero n π.ne_zero), Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul, residueAbsoluteNNReal_pow_inv hπ, ENNReal.coe_pow]
  have hBfin (n : ℕ) : μF (B n) ≠ ⊤ := by
    rw [hBmass]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hOfin.ne
  have hBreal (n : ℕ) : (μF.real (B n) : ℂ) = q ^ n * (μF.real O : ℂ) := by
    simp only [measureReal_def, hBmass, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal, Complex.ofReal_mul, Complex.ofReal_pow, q]
  have hπlt : v (π : F) < 1 := (isUniformizingElement_of_ord_eq_one hπ).1
  have hπ0 : v (π : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr π.ne_zero
  have hzero (n : ℕ) : (0 : F) ∈ B n := by
    change (π : F) ^ n * 0 ∈ O
    rw [mul_zero]
    exact zero_mem _
  have hvaluation {c : F} {e : ℤ} (he : v c = v (π : F) ^ e) (n : ℕ) :
      v ((π : F) ^ n * c) = v (π : F) ^ ((n : ℤ) + e) := by
    rw [map_mul, map_pow, he, zpow_add₀ hπ0, zpow_natCast]
  have hBiff {c : F} {e : ℤ} (he : v c = v (π : F) ^ e) (n : ℕ) :
      c ∈ B n ↔ 0 ≤ (n : ℤ) + e := by
    change v ((π : F) ^ n * c) ≤ 1 ↔ _
    rw [hvaluation he n, zpow_le_one_iff_right_of_lt_one₀ (pos_of_ne_zero hπ0) hπlt]
  have hSiff {c : F} {e : ℤ} (he : v c = v (π : F) ^ e) (n : ℕ) :
      c ∈ S n ↔ (n : ℤ) + e = -1 := by
    change (c ∈ B (n + 1) ∧ c ∉ B n) ↔ _
    rw [hBiff he (n + 1), hBiff he n]
    omega
  have hBsucc (n : ℕ) : B n ⊆ B (n + 1) := by
    intro c hc
    by_cases hc0 : c = 0
    · simpa only [hc0] using hzero (n + 1)
    obtain ⟨e, he⟩ := (isUniformizingElement_of_ord_eq_one hπ).2 c hc0
    rw [hBiff he n] at hc
    rw [hBiff he (n + 1)]
    omega
  have hDisj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro c hi hj
    have hc : c ≠ 0 := fun h => hi.2 (h ▸ hzero i)
    obtain ⟨e, he⟩ := (isUniformizingElement_of_ord_eq_one hπ).2 c hc
    rw [hSiff he i] at hi
    rw [hSiff he j] at hj
    exact hij (by omega)
  have hUnion : (⋃ n, S n) = Oᶜ := by
    ext c
    rw [mem_iUnion, mem_compl_iff, ← hB0]
    by_cases hc : c = 0
    · subst c
      exact iff_of_false (fun ⟨n, hn⟩ => hn.2 (hzero n)) (fun h => h (hzero 0))
    obtain ⟨e, he⟩ := (isUniformizingElement_of_ord_eq_one hπ).2 c hc
    simp only [hSiff he, hBiff he, Nat.cast_zero, zero_add]
    constructor
    · rintro ⟨n, hn⟩
      omega
    · intro he'
      refine ⟨(-1 - e).toNat, ?_⟩
      omega
  have hValO : EqOn f (fun _ => (1 : ℂ)) O := by
    intro c hc
    change spherical hπ χ (_ * _) = 1
    rw [spherical_mul_integral hπ χ _ (transvectionUnit_mem_maximalCompact k k' _ hc)]
    rw [← one_mul (permutation (m + 1) F s)⁻¹,
      spherical_mul_integral hπ χ _ (inv_mem (permutation_mem_maximalCompact s)), spherical_one]
  have hValS (n : ℕ) : EqOn f (fun _ => x ^ (n + 1)) (S n) := by
    intro c hc
    have hc0 : c ≠ 0 := fun h => hc.2 (h ▸ hzero n)
    obtain ⟨e, he⟩ := (isUniformizingElement_of_ord_eq_one hπ).2 c hc0
    have hn := (hSiff he n).mp hc
    have hc' : v ((π : F) ^ (n + 1) * c) = 1 := by
      rw [hvaluation he (n + 1), show ((n + 1 : ℕ) : ℤ) + e = 0 by omega, zpow_zero]
    simp only [f, s, spherical, iwasawaExponent_simpleReflection hπ hk c hc0 (n + 1) hc',
      ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, x]
  have hχpos : PositiveSpherical.rootValue F (normCharacter χ) k k' < 1 := by
    apply Units.val_lt_val.mp
    apply NNReal.coe_lt_coe.mp
    simpa only [norm_rootValue, Units.val_one, NNReal.coe_one] using hχ
  have hcont : Continuous f := by
    have hc : Continuous (fun c : F => fun _ : InversionRoot s => c) :=
      continuous_pi fun _ => continuous_id
    simpa only [f, s, Function.comp_def, intertwiningIntegrand,
      PositiveSpherical.inversionCoordinates_symm_simpleReflection hk, mul_one] using
      (continuous_intertwiningIntegrand (w := s) (continuous_spherical hπ χ)
        (1 : GeneralLinear (m + 1) F)).comp hc
  have hInt : Integrable f μF := by
    refine ⟨hcont.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [PositiveSpherical.intertwining_simpleReflection hk, f, s, mul_one, enorm_spherical]
      using PositiveSpherical.intertwining_simpleReflection_lt_top hk hπ μF hχpos
  have hSIntegral (n : ℕ) :
      (∫ c in S n, f c ∂μF) = (μF.real O : ℂ) * (1 - q⁻¹) * z ^ (n + 1) := by
    have hmass : μF.real (S n) = μF.real (B (n + 1)) - μF.real (B n) :=
      measureReal_sdiff (hBsucc n) (hB n) (hBfin (n + 1))
    rw [setIntegral_congr_fun (hS n) (hValS n), integral_const, measureReal_restrict_apply_univ,
      Complex.real_smul, hmass, Complex.ofReal_sub, hBreal, hBreal, hz, mul_pow]
    simp only [pow_succ]
    field_simp [hq]
  have hCover : O ∪ (⋃ n, S n) = univ := by rw [hUnion, union_compl_self]
  have hOU : Disjoint O (⋃ n, S n) := hUnion ▸ disjoint_compl_right
  rw [intertwining_simpleReflection μF hk]
  simp only [mul_one]
  change (∫ c, f c ∂μF) = (μF.real O : ℂ) * gindikinKarpelevichFactor F z
  rw [← setIntegral_univ, ← hCover, setIntegral_union hOU (MeasurableSet.iUnion hS)
    hInt.integrableOn hInt.integrableOn, integral_iUnion hS hDisj hInt.integrableOn,
    setIntegral_congr_fun hO hValO, integral_const, measureReal_restrict_apply_univ]
  simp_rw [Complex.real_smul, mul_one, hSIntegral, pow_succ',
    ← mul_assoc ((μF.real O : ℂ) * (1 - q⁻¹)),
    tsum_mul_left, tsum_geometric_of_norm_lt_one (show ‖z‖ < 1 from hχ)]
  have hz₁ : 1 - z ≠ 0 := by
    intro he
    have hz' : z = 1 := (sub_eq_zero.mp he).symm
    change ‖z‖ < 1 at hχ
    rw [hz', norm_one] at hχ
    exact (lt_irrefl _ hχ)
  change (μF.real O : ℂ) + ((μF.real O : ℂ) * (1 - q⁻¹) * z) * (1 - z)⁻¹ =
    (μF.real O : ℂ) * ((1 - q⁻¹ * z) / (1 - z))
  field_simp [hz₁]
  ring

end Langlands.GeneralLinear.ComplexSpherical
