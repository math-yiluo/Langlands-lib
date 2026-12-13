import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteWhittakerLine
import Langlands.Global.Factors.HeckeCompletedLFunctionPoles
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # The finite Euler factor of the exceptional rank-two Whittaker expression -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Set Langlands.Global Langlands.Global.CompletionPadic
open LocalFactor.Archimedean HeckeEulerProduct
open scoped NNReal _root_.Topology

universe u

variable (K : Type u) [Field K] [NumberField K]

/-- The complex Tate denominators for the idele norm character. -/
def kpRankTwoRootGammaDenominator (t : ℂ) : ℂ :=
  ∏ _w : NumberField.InfinitePlace K, gammaComplex.denominator (1 + t)

theorem differentiable_kpRankTwoRootGammaDenominator :
    Differentiable ℂ (kpRankTwoRootGammaDenominator K) :=
  differentiable_finset_prod_fun fun _ _ =>
    gammaComplex.entire.comp (by fun_prop)

/-- The finite Euler product appearing in the rank-two Whittaker coefficient. -/
def kpRankTwoWhittakerEulerFactor (n : ℕ) (z : ℂ) : ℂ :=
  (inverseEulerProduct (HeckeCharacter.normPower K (1 + (n : ℂ) * z)) 1)⁻¹

/-- The factor that removes the complex Tate factors and the powers of π
from the completed rank-two Whittaker expression. -/
def kpRankTwoWhittakerArchimedeanCorrection (n : ℕ) (z : ℂ) : ℂ :=
  ((Real.pi : ℂ) ^ Fintype.card (NumberField.InfinitePlace K))⁻¹ *
    kpRankTwoRootGammaDenominator K (1 + (n : ℂ) * z)

theorem differentiable_kpRankTwoWhittakerArchimedeanCorrection (n : ℕ) :
    Differentiable ℂ (kpRankTwoWhittakerArchimedeanCorrection K n) :=
  (differentiable_const _).mul ((differentiable_kpRankTwoRootGammaDenominator K).comp (by fun_prop))

private theorem norm_normPower_onIdeles (a : ℂ) (x : Ideles K) :
    ‖((HeckeCharacter.normPower K a).onIdeles x : ℂ)‖ =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ)) ^ a.re := by
  rw [HeckeCharacter.normPower_onIdeles,
    Complex.norm_cpow_eq_rpow_re_of_pos (IdeleAbsoluteValue.full_pos K x)]

variable {K} [IsTotallyComplex K]

omit [IsTotallyComplex K] in
private theorem complexDenominator_normPower_one {v : NumberField.InfinitePlace K} (hv : v.IsComplex)
    {d : ComplexCharacterData}
    (hd : HeckeFunctionalEquation.IsComplexCharacterPresentation hv
      ((HeckeCharacter.normPower K 1).infiniteComponent v) d) (t : ℂ) :
    d.lFactor.denominator t = gammaComplex.denominator (1 + t) := by
  have h := complexCharacterData_lFactor_denominator_eq_of_twist
    (d := ComplexCharacterData.trivial) (d' := d) (a := 1) (s := t)
  have hval (z : ℂˣ) : (d.character z : ℂ) =
      ComplexCharacterData.trivial.character z * ((‖(z : ℂ)‖ : ℝ) : ℂ) ^ ((2 : ℂ) * 1) := by
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv
    let x := (Units.mapEquiv e.toMulEquiv).symm z
    have hx : Units.map e.toMonoidHom x = z := (Units.mapEquiv e.toMulEquiv).apply_symm_apply z
    have hnorm : ‖(x : InfiniteCompletion K v)‖ = ‖(z : ℂ)‖ := by
      have he := (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
        (map_zero _) (x : InfiniteCompletion K v)
      rw [← InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hv] at he
      exact he.symm.trans (congrArg (fun w : ℂˣ => ‖(w : ℂ)‖) hx)
    have hdx := hd x
    change d.character (Units.map e.toMonoidHom x) = _ at hdx
    rw [hx] at hdx
    change d.character z = (HeckeCharacter.normPower K 1).onIdeles
      (infiniteIdeleInclusion K v x) at hdx
    rw [hdx, HeckeCharacter.normPower_onIdeles, IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion,
      hv.mult_eq_two, hnorm]
    simp [ComplexCharacterData.trivial, Complex.cpow_ofNat]
  simpa [ComplexCharacterData.trivial, ComplexCharacterData.lFactor, complexTateL,
    LocalFactor.ReciprocalEntire.shift, add_comm] using h hval

set_option maxHeartbeats 800000 in
/-- On a right half-plane, the finite Euler product for the rank-two root equals
the completed L-function with its complex factors removed. The cutoff depends on
the completed L-function and the covering degree. -/
theorem exists_kpRankTwoWhittakerEulerFactor_eq {n : ℕ} [NeZero n] {Λ : ℂ → ℂ}
    (hΛ : (HeckeCharacter.normPower K 1).IsCompletedLFunction Λ) :
    ∃ b : ℝ, 0 < b ∧
      ContinuousOn (kpRankTwoWhittakerEulerFactor K n) {z | b < z.re} ∧
      ∀ z, b < z.re → kpRankTwoWhittakerEulerFactor K n z =
        ((Real.pi : ℂ) ^ Fintype.card (NumberField.InfinitePlace K) * Λ (1 + (n : ℂ) * z)) *
          kpRankTwoWhittakerArchimedeanCorrection K n z := by
  classical
  obtain ⟨_, σ₀, dR, dC, _, hC, hprod⟩ := hΛ
  let t (z : ℂ) := 1 + (n : ℂ) * z
  let b := max 1 σ₀
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have ht (z : ℂ) : (t z).re = 1 + (n : ℝ) * z.re := by simp [t, Complex.mul_re]
  have htpos (z : ℂ) (hz : b < z.re) : 1 < (t z).re := by
    rw [ht]
    exact lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (hb.trans hz))
  have hσ (z : ℂ) (hz : b < z.re) : σ₀ < (t z).re :=
    ((le_max_right 1 σ₀).trans_lt hz).trans_le (by
      rw [ht]
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (hb.trans hz).le])
  have hβ (a : ℂ) := norm_finiteComponent_uniformizer_of_norm_onIdeles (norm_normPower_onIdeles K a)
  have hβ₁ := hβ 1
  rw [Complex.one_re] at hβ₁
  have hdom (z : ℂ) (hz : b < z.re) : 1 < 1 + (t z).re := by linarith [htpos z hz]
  have hshift (z : ℂ) (hz : b < z.re) :
      kpRankTwoWhittakerEulerFactor K n z =
        (inverseEulerProduct (HeckeCharacter.normPower K 1) (t z))⁻¹ := by
    have hdom' : 1 < (t z).re + (1 : ℂ).re := by
      rw [Complex.one_re]
      linarith [htpos z hz]
    have hp := hasProd_lFactor (hβ (t z)) hdom'
    have hp' := hasProd_lFactor hβ₁ (hdom z hz)
    exact hp.unique (by
      simpa only [t, HeckeCharacter.normPower_add, finiteTateFactor_mul_normPower] using hp')
  refine ⟨b, hb, ?_, ?_⟩
  · have hc : ContinuousOn (fun z => inverseEulerProduct (HeckeCharacter.normPower K 1) (t z))
        {z | b < z.re} :=
      (differentiableOn_inverseEulerProduct hβ₁).continuousOn.comp
        (by fun_prop) (fun z hz => hdom z hz)
    exact (hc.inv₀ (fun z hz => inverseEulerProduct_ne_zero hβ₁ (hdom z hz))).congr
      (fun z hz => hshift z hz)
  · intro z hz
    have : IsEmpty {w : NumberField.InfinitePlace K // w.IsReal} :=
      ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val)) w.2⟩
    let e : NumberField.InfinitePlace K ≃ {w : NumberField.InfinitePlace K // w.IsComplex} :=
      Equiv.subtypeUnivEquiv (fun w => IsTotallyComplex.isComplex w) |>.symm
    have hΓ : (∏ w, (dC w).lFactor.denominator (t z)) =
        kpRankTwoRootGammaDenominator K (t z) := by
      rw [← e.prod_comp]
      exact Finset.prod_congr rfl fun w _ => complexDenominator_normPower_one
        (e w).property (hC (e w)) (t z)
    have heq := (hasProd_lFactor hβ₁ (hdom z hz)).unique (hprod (t z) (hσ z hz))
    rw [hshift z hz, heq, Finset.prod_of_isEmpty, one_mul, hΓ]
    unfold kpRankTwoWhittakerArchimedeanCorrection
    change Λ (t z) * kpRankTwoRootGammaDenominator K (t z) =
      ((Real.pi : ℂ) ^ Fintype.card (NumberField.InfinitePlace K) * Λ (t z)) *
        (((Real.pi : ℂ) ^ Fintype.card (NumberField.InfinitePlace K))⁻¹ * kpRankTwoRootGammaDenominator K (t z))
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hπ]

section RootLine

variable {ι : Type*} [Fintype ι]

/-- The product of complex normalizing factors on the trace-zero line. -/
def kpRankTwoWhittakerLineNormalization (n : ℕ) (k : ι → Fin 2 → ℤ)
    (s : ι → Fin 2 → ℂ) (z : ℂ) : ℂ :=
  ∏ w, kpComplexNormalizedWhittakerFactor n (k w) (s w + z • kpRankTwoRootDirection)

theorem kpRankTwoArchimedeanWhittakerLineProduct_eq_mul (n : ℕ)
    (k : ι → Fin 2 → ℤ) (s : ι → Fin 2 → ℂ) (J : ι → (Fin 2 → ℂ) → ℂ) (z : ℂ) :
    kpRankTwoArchimedeanWhittakerLineProduct n k s J z =
      kpRankTwoWhittakerLineNormalization n k s z * kpRankTwoJacquetLineProduct s J z :=
  Finset.prod_mul_distrib

theorem meromorphic_kpRankTwoWhittakerLineNormalization (n : ℕ)
    (k : ι → Fin 2 → ℤ) (s : ι → Fin 2 → ℂ) :
    Meromorphic (kpRankTwoWhittakerLineNormalization n k s) := by
  apply Meromorphic.fun_prod
  intro w _
  let t (z : ℂ) := s w + z • kpRankTwoRootDirection
  have ht : Differentiable ℂ t := (differentiable_const _).add
    (differentiable_id.smul_const kpRankTwoRootDirection)
  have hΓdiff := (differentiable_kpComplexMetaplecticGammaFactor_inv (n := n) (k w)).comp ht
  have hLdiff := (differentiable_kpComplexMetaplecticLProduct_inv (n := n) (k w)).comp ht
  have hΓ : Meromorphic (fun z => (kpComplexMetaplecticGammaFactor n (k w) (t z))⁻¹) :=
    fun z => (hΓdiff.analyticAt z).meromorphicAt
  have hL : Meromorphic (fun z => (kpComplexMetaplecticLProduct n (k w) (t z))⁻¹) :=
    fun z => (hLdiff.analyticAt z).meromorphicAt
  exact hΓ.fun_mul (by simpa only [inv_inv] using hL.fun_inv)

private theorem kpRankTwoWhittakerLineNormalization_analyticAt_zero {n : ℕ} [NeZero n]
    (k : ι → Fin 2 → ℤ) (s : ι → Fin 2 → ℂ) (hs : ∀ w, 0 < (s w 0 - s w 1).re) :
    AnalyticAt ℂ (kpRankTwoWhittakerLineNormalization n k s) 0 := by
  apply Finset.analyticAt_fun_prod
  intro w _
  let t (z : ℂ) := s w + z • kpRankTwoRootDirection
  have ht : Differentiable ℂ t := (differentiable_const _).add
    (differentiable_id.smul_const kpRankTwoRootDirection)
  have hΓ := (differentiable_kpComplexMetaplecticGammaFactor_inv (n := n) (k w)).comp ht
  have hL : AnalyticAt ℂ (fun z => (kpComplexMetaplecticLProduct n (k w) (t z))⁻¹) 0 :=
    ((differentiable_kpComplexMetaplecticLProduct_inv (n := n) (k w)).comp ht).analyticAt 0
  have hL₀ : (kpComplexMetaplecticLProduct n (k w) (t 0))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply kpComplexMetaplecticLProduct_ne_zero (NeZero.pos n) (k w)
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    change -((n : ℝ)⁻¹) < (t 0 0 - t 0 1).re
    simpa only [t, zero_smul, add_zero] using
      (neg_nonpos.mpr (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_lt (hs w)
  have hL' := hL.inv hL₀
  change AnalyticAt ℂ (fun z => ((kpComplexMetaplecticLProduct n (k w) (t z))⁻¹)⁻¹) 0 at hL'
  exact (hΓ.analyticAt 0).mul (by simpa only [inv_inv] using hL')

end RootLine

omit [IsTotallyComplex K] in
theorem kpRankTwoFiniteRootLFunction_eq_exceptional {n : ℕ}
    (k : NumberField.InfinitePlace K → Fin 2 → ℤ) (s : NumberField.InfinitePlace K → Fin 2 → ℂ)
    (hk : ∀ w, k w 0 = k w 1) (hs : ∀ w, (n : ℂ) * (s w 0 - s w 1) = 1)
    (Λ : ℂ → ℂ) (t : ℂ) :
    kpFiniteRootLFunction n k s 0 1 Λ t = Λ t * kpRankTwoRootGammaDenominator K t := by
  unfold kpFiniteRootLFunction kpRankTwoRootGammaDenominator
  congr 1
  exact Finset.prod_congr rfl fun w _ => by simp [hk w, hs w, add_comm]

omit [IsTotallyComplex K] in
/-- The simple pole of the norm-character L-function at zero cancels the
vanishing normalizer in the exceptional Whittaker limit. -/
theorem exists_kpRankTwoWhittaker_scalarLimit {n : ℕ} [NeZero n]
    {Λ : ℂ → ℂ} (hΛ : (HeckeCharacter.normPower K 1).IsCompletedLFunction Λ)
    (k : NumberField.InfinitePlace K → Fin 2 → ℤ) (s : NumberField.InfinitePlace K → Fin 2 → ℂ)
    (hk : ∀ w, k w 0 = k w 1) (hs : ∀ w, (n : ℂ) * (s w 0 - s w 1) = 1)
    {A : ℂ → ℂ} (hA : ContinuousAt A 0) (hA₀ : A 0 ≠ 0) {P₀ : ℂ} (hP₀ : P₀ ≠ 0) :
    let B (z : ℂ) := (kpFiniteRootLFunction n k s 0 1 Λ ((n : ℂ) * z))⁻¹ * P₀
    let G := kpRankTwoWhittakerArchimedeanCorrection K n
    let Q := kpRankTwoWhittakerLineNormalization n k s
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), B z ≠ 0) ∧
      ∃ C : ℂ, C ≠ 0 ∧ Tendsto (fun z => (z / 2) * (G z * Q z / A z) / B z) (𝓝[≠] 0) (𝓝 C) := by
  let B (z : ℂ) := (kpFiniteRootLFunction n k s 0 1 Λ ((n : ℂ) * z))⁻¹ * P₀
  let G := kpRankTwoWhittakerArchimedeanCorrection K n
  let Q := kpRankTwoWhittakerLineNormalization n k s
  let t (z : ℂ) := (n : ℂ) * z
  let D (z : ℂ) := kpRankTwoRootGammaDenominator K (t z)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ht : Differentiable ℂ t := by unfold t; fun_prop
  have hD : ContinuousAt D 0 :=
    ((differentiable_kpRankTwoRootGammaDenominator K).comp ht).continuous.continuousAt
  have hD₀ : D 0 ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
      inv_ne_zero (Gammaℂ_ne_zero_of_re_pos (by simp [t]))
  have hG : ContinuousAt G 0 :=
    (differentiable_kpRankTwoWhittakerArchimedeanCorrection K n).continuous.continuousAt
  have hG₀ : G 0 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Finset.prod_ne_zero_iff.mpr fun _ _ =>
        inv_ne_zero (Gammaℂ_ne_zero_of_re_pos (by norm_num)))
  have hspos (w : NumberField.InfinitePlace K) : 0 < (s w 0 - s w 1).re := by
    have hr := congrArg Complex.re (hs w)
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.one_re] at hr
    exact pos_of_mul_pos_right (hr ▸ zero_lt_one) (Nat.cast_nonneg n)
  have hQ : ContinuousAt Q 0 :=
    (kpRankTwoWhittakerLineNormalization_analyticAt_zero k s hspos).continuousAt
  have hQ₀ : Q 0 ≠ 0 := by
    simpa [Q, kpRankTwoArchimedeanWhittakerLineProduct, kpRankTwoWhittakerLineNormalization]
      using kpRankTwoArchimedeanWhittakerLineProduct_ne_zero (NeZero.pos n) k
        (s := s) (J := fun _ _ => 1) (z := 0)
        (fun w => by simpa using hspos w) (by simp [kpRankTwoJacquetLineProduct])
  have hnorm (x : Ideles K) : ((HeckeCharacter.normPower K 1).onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ) =
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) := by
    rw [HeckeCharacter.normPower_onIdeles, Complex.cpow_one, Complex.cpow_zero, mul_one]
  obtain ⟨c, hc, hc₀, hcEq⟩ :=
    ((heckeCompletedLFunctionPoles_proof K _ Λ hΛ 0).1 (Or.inr hnorm))
  have htend : Tendsto t (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [t, mul_zero] using (ht.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hn hz
  have hmer : MeromorphicAt Λ 0 := hΛ.1 0 (mem_univ 0)
  have hEq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), t z * Λ (t z) = c (t z) := by
    filter_upwards [htend.eventually (hcEq.filter_mono nhdsWithin_le_nhds),
      htend.eventually hmer.eventually_analyticAt] with z hzEq hzAn
    simpa only [sub_zero] using hzEq hzAn
  have hΛ₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Λ (t z) ≠ 0 := by
    filter_upwards [hEq, htend.eventually
      ((hc.continuousAt.eventually_ne hc₀).filter_mono nhdsWithin_le_nhds)] with z hz hcne
    intro hz₀
    exact hcne (by rw [← hz, hz₀, mul_zero])
  have hprod₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Λ (t z) * D z ≠ 0 :=
    (hΛ₀.and ((hD.eventually_ne hD₀).filter_mono nhdsWithin_le_nhds)).mono
      fun _ h => mul_ne_zero h.1 h.2
  have hB (z : ℂ) : B z = (Λ (t z) * D z)⁻¹ * P₀ := by
    change (kpFiniteRootLFunction n k s 0 1 Λ (t z))⁻¹ * P₀ = _
    rw [kpRankTwoFiniteRootLFunction_eq_exceptional k s hk hs]
  have hB₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B z ≠ 0 :=
    hprod₀.mono (fun z hz => by rw [hB z]; exact mul_ne_zero (inv_ne_zero hz) hP₀)
  refine ⟨hB₀,
    (c 0 * (G 0 * Q 0 * D 0)) / (2 * n * (A 0 * P₀)), ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero hc₀ (mul_ne_zero (mul_ne_zero hG₀ hQ₀) hD₀))
      (mul_ne_zero (mul_ne_zero two_ne_zero hn) (mul_ne_zero hA₀ hP₀))
  · have hc' : ContinuousAt (fun z => c (t z)) 0 := by
      exact (show ContinuousAt c (t 0) by simpa [t] using hc.continuousAt).comp
        ht.continuous.continuousAt
    have hden : ContinuousAt (fun z => (2 : ℂ) * n * (A z * P₀)) 0 :=
      (continuousAt_const (y := (2 : ℂ) * n)).mul (hA.mul continuousAt_const)
    have hlim := ((hc'.mul ((hG.mul hQ).mul hD)).div hden
      (mul_ne_zero (mul_ne_zero two_ne_zero hn) (mul_ne_zero hA₀ hP₀))).tendsto.mono_left
      (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    change Tendsto (fun z => c (t z) * (G z * Q z * D z) / (2 * n * (A z * P₀))) _
      (𝓝 (c (t 0) * (G 0 * Q 0 * D 0) / (2 * n * (A 0 * P₀)))) at hlim
    rw [show t 0 = 0 by simp [t]] at hlim
    change Tendsto (fun z => (z / 2) * (G z * Q z / A z) / B z) _ _
    apply hlim.congr'
    filter_upwards [hEq, hprod₀, (hA.eventually_ne hA₀).filter_mono nhdsWithin_le_nhds] with z hz hne hAz
    rw [← hz, hB]
    dsimp [t]
    obtain ⟨hΛne, hDne⟩ := mul_ne_zero_iff.mp hne
    field_simp [hn, hΛne, hDne, hAz, hP₀]

end Langlands.KazhdanPatterson
