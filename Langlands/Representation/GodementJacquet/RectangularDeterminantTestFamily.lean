import Langlands.Analysis.DistributionFamilyIntegral
import Langlands.Analysis.FixedSupportTestFamily
import Langlands.Representation.GodementJacquet.ComplexDeterminantTestFamily
import Langlands.Representation.GodementJacquet.ComplexMatrixHaar
import Langlands.Representation.GodementJacquet.RealDeterminantTestFamily
import Langlands.Representation.GodementJacquet.RectangularDeterminantChangeOfVariables

/-!
# Determinant distributions on rectangular matrix tests

Integrating over the extra columns turns a smooth compact test on `(A, Y)` into
a smooth compact test in the square matrix `A`. This gives the entire
continuation of the Gamma-normalized integral in the coordinates `Y = A * X`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal

namespace Langlands.GodementJacquet

open Langlands.Analysis Langlands.Analysis.SeveralComplex
open Langlands.GeneralLinear Langlands.RankinSelberg Langlands.RankinSelberg.GLDeterminantDensity
open Langlands.Global.RankinSelbergGlobal.ComplexTateProduct
open Complex (Gammaℝ)

private theorem compactFiberIntegral
    {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure Y) [IsFiniteMeasureOnCompacts ρ] (Φ : ℂ × (A × Y) → ℂ)
    (hΦ : ContDiff ℝ ∞ Φ) (hhol : ∀ A Y, Differentiable ℂ (fun u => Φ (u, A, Y)))
    {S : Set (A × Y)} (hS : IsCompact S) (hzero : ∀ u p, p ∉ S → Φ (u, p) = 0) :
    let F (u : ℂ) (A : A) := ∫ Y, Φ (u, A, Y) ∂ρ
    ContDiff ℝ ∞ (fun p : ℂ × A => F p.1 p.2) ∧
      (∀ A, Differentiable ℂ (fun u => F u A)) ∧ ∀ u A, A ∉ Prod.fst '' S → F u A = 0 := by
  dsimp only
  let ψ (y : Y) (p : ℂ × A) := Φ (p.1, p.2, y)
  have hψ : ContDiff ℝ ∞ (fun p : Y × (ℂ × A) => ψ p.1 p.2) :=
    hΦ.comp (by fun_prop)
  have hyzero (u : ℂ) (a : A) (y : Y) (hy : y ∉ Prod.snd '' S) :
      Φ (u, a, y) = 0 :=
    hzero u (a, y) (fun h => hy ⟨(a, y), h, rfl⟩)
  have hfamily : SmoothCompactFamily ψ :=
    ⟨fun y => hψ.comp (contDiff_const.prodMk contDiff_id),
      fun i => continuous_iteratedFDeriv_snd hψ i,
      ⟨Prod.snd '' S, hS.image continuous_snd, fun y hy p => hyzero p.1 p.2 y hy⟩⟩
  refine ⟨contDiff_integral_family (μ := ρ) hfamily, ?_, ?_⟩
  · intro a
    let f (p : ℂ × ℂ) (y : Y) := Φ (p.1, a, y)
    have hfhol (y : Y) : Differentiable ℂ (fun p : ℂ × ℂ => f p y) :=
      (hhol a y).comp differentiable_fst
    have hfc : Continuous (fun q : (ℂ × ℂ) × Y => f q.1 q.2) :=
      hΦ.continuous.comp (by fun_prop)
    have hfmeas (p : ℂ × ℂ) : AEStronglyMeasurable (f p) ρ :=
      (hfc.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    have hdiff := differentiableOn_univ.mp <|
      differentiableOn_integral_of_commonCompactSupport ρ f isOpen_univ
        (fun y => (hfhol y).differentiableOn) (fun p _ => hfmeas p)
        hfc.norm.continuousOn (hS.image continuous_snd) (fun p _ y => hyzero p.1 a y)
    exact hdiff.comp (show Differentiable ℂ (fun u : ℂ => (u, (0 : ℂ))) by fun_prop)
  · intro u a ha
    have he (y : Y) : Φ (u, a, y) = 0 :=
      hzero u (a, y) (fun h => ha ⟨(a, y), h, rfl⟩)
    simp only [he, integral_zero]

section MatrixIntegrals

variable {K : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]

local instance rectangularGLMeasurable (b : ℕ) : MeasurableSpace (GeneralLinear b K) := borel _
local instance rectangularGLBorel (b : ℕ) : BorelSpace (GeneralLinear b K) := ⟨rfl⟩

local notation "Sq[" b "]" => Matrix (Fin b) (Fin b) K
local notation "Rect[" b "," a "]" => Matrix (Fin b) (Fin a) K

local instance rectangularTestMatrixSecondCountable (b a : ℕ) :
    SecondCountableTopology (Rect[b,a]) :=
  inferInstanceAs (SecondCountableTopology (Fin b → Fin a → K))

local instance rectangularTestMatrixBorel (b a : ℕ) : BorelSpace (Rect[b,a]) :=
  inferInstanceAs (BorelSpace (Fin b → Fin a → K))

local instance rectangularTestMatrixSigmaCompact (b a : ℕ) : SigmaCompactSpace (Rect[b,a]) :=
  inferInstanceAs (SigmaCompactSpace (Fin b → Fin a → K))

/-- Pull back a test by the rectangular change of variables, including its
positive determinant power. -/
def rectangularDeterminantWeightedTest {b a : ℕ} (χ : K →*₀ ℝ≥0)
    (f : Sq[b] × Rect[b,a] → ℂ) (p : GeneralLinear b K × Rect[b,a]) : ℂ :=
  (↑(χ p.1.val.det ^ (b + a)) : ℂ) * f (p.1.val, p.1.val * p.2)

private theorem integral_weightedTest {b a : ℕ}
    (ν : Measure K) [ν.IsAddHaarMeasure] (χ : K →*₀ ℝ≥0) (hχ : Continuous χ)
    (hscale : ∀ x : K, x ≠ 0 → ν.map (fun y => x * y) = (χ x)⁻¹ • ν)
    (μ : Measure (Sq[b])) [IsFiniteMeasureOnCompacts μ]
    (ρ : Measure (Rect[b,a])) [ρ.IsAddHaarMeasure] [SFinite ρ]
    (f : Sq[b] × Rect[b,a] → ℂ) (w : Sq[b] → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hw : Measurable w) (hwn : Continuous (fun A => ‖w A‖))
    (hwzero : ∀ A, A.det = 0 → w A = 0) :
    let fw (p : Sq[b] × Rect[b,a]) := f p * w p.1
    Integrable (rectangularDeterminantWeightedTest χ fw) ((weightedRestriction b χ μ).prod ρ) ∧
      (∫ p, rectangularDeterminantWeightedTest χ fw p ∂(weightedRestriction b χ μ).prod ρ) =
        ∫ A, (∫ Y, f (A, Y) ∂ρ) * w A ∂μ := by
  dsimp only
  let fw (p : Sq[b] × Rect[b,a]) := f p * w p.1
  let R := range (Units.val : GeneralLinear b K → Sq[b])
  let η := (weightedRestriction b χ μ).prod ρ
  let T (p : GeneralLinear b K × Rect[b,a]) := (p.1.val, p.1.val * p.2)
  let d (p : GeneralLinear b K × Rect[b,a]) := χ p.1.val.det ^ (b + a)
  have he := (isOpenEmbedding_generalLinear_val (K := K) b).measurableEmbedding
  have hv : Measurable (fun p : GeneralLinear b K × Rect[b,a] => p.1.val) :=
    he.measurable.comp measurable_fst
  have hT : Measurable T := by
    refine hv.prodMk (Measurable.of_eval_matrix _ fun i j => ?_)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (hv.eval_matrix).mul (measurable_snd.eval_matrix)
  have hd : Measurable d := by
    have hm : Measurable (fun A : Sq[b] => χ A.det) := (hχ.comp continuous_id.matrix_det).measurable
    exact (hm.comp hv).pow_const _
  have hmap : (η.withDensity (fun p => (d p : ℝ≥0∞))).map T = (μ.restrict R).prod ρ := by
    simpa only [d, ENNReal.coe_pow] using rectangularDeterminantChangeOfVariables K b a ν χ
      hχ hscale μ ρ
  have hmeas : Measurable fw := hf.measurable.mul (hw.comp measurable_fst)
  have hnorm : Continuous (fun p => ‖fw p‖) := by
    convert hf.norm.mul (hwn.comp continuous_fst) using 1
    exact funext fun p => norm_mul (f p) (w p.1)
  have hsupport : HasCompactSupport (fun p => ‖fw p‖) := by
    refine HasCompactSupport.intro hfc fun p hp => ?_
    simp [fw, image_eq_zero_of_notMem_tsupport hp]
  have hi : Integrable fw ((μ.restrict R).prod ρ) :=
    (integrable_norm_iff hmeas.aestronglyMeasurable).mp (hnorm.integrable_of_hasCompactSupport hsupport)
  have hiMap := hi
  rw [← hmap] at hiMap
  have hiD : Integrable (fun p => d p • fw (T p)) η :=
    (integrable_withDensity_iff_integrable_smul hd).mp (hiMap.comp_measurable hT)
  have hmul (p : GeneralLinear b K × Rect[b,a]) :
      d p • fw (T p) = rectangularDeterminantWeightedTest χ fw p := by
    rw [NNReal.smul_def, Complex.real_smul]
    rfl
  change Integrable (rectangularDeterminantWeightedTest χ fw) η ∧ _
  refine ⟨by simpa only [hmul] using hiD, ?_⟩
  calc
    (∫ p, rectangularDeterminantWeightedTest χ fw p ∂η) =
        ∫ p, fw (T p) ∂η.withDensity (fun p => (d p : ℝ≥0∞)) := by
      simpa only [Function.comp_apply, hmul] using (integral_withDensity_eq_integral_smul hd (fw ∘ T)).symm
    _ = ∫ p, fw p ∂(μ.restrict R).prod ρ := by rw [← integral_map hT.aemeasurable
      hmeas.aestronglyMeasurable, hmap]
    _ = ∫ A in R, (∫ Y, f (A, Y) ∂ρ) * w A ∂μ := by
      rw [integral_prod _ hi]
      simp only [fw, integral_mul_const]
    _ = ∫ A, (∫ Y, f (A, Y) ∂ρ) * w A ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro A hA
      have hdet : A.det = 0 := by
        by_contra hn
        have hunit := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hn)
        exact hA ⟨hunit.unit, hunit.unit_spec⟩
      simp only [hwzero A hdet, mul_zero]

/-- Continuation in the compact test parameter and determinant exponent for
tests on a square block and its extra columns. -/
def RectangularDeterminantTestFamilyFor (χ : K →*₀ ℝ≥0)
    (weight : (b : ℕ) → ℂ → Sq[b] → ℂ) (normalizer : ℕ → ℂ → ℂ) : Prop :=
  ∀ (b a : ℕ), 0 < b → ∀ (μ : Measure (Sq[b])) [μ.IsAddHaarMeasure]
    (ρ : Measure (Rect[b,a])) [ρ.IsAddHaarMeasure] [SFinite ρ]
    (Φ : ℂ × (Sq[b] × Rect[b,a]) → ℂ),
    ContDiff ℝ ∞ Φ →
    (∀ A Y, Differentiable ℂ (fun u => Φ (u, A, Y))) →
    (∃ S : Set (Sq[b] × Rect[b,a]), IsCompact S ∧ ∀ u p, p ∉ S → Φ (u, p) = 0) →
    ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ u z, 0 < z.re →
      let f (p : Sq[b] × Rect[b,a]) := Φ (u, p) * weight b z p.1
      Integrable (rectangularDeterminantWeightedTest χ f) ((weightedRestriction b χ μ).prod ρ) ∧
      H (u, z) = normalizer b z *
        ∫ p, rectangularDeterminantWeightedTest χ f p ∂(weightedRestriction b χ μ).prod ρ

private theorem rectangularDeterminantTestFamily_of_square
    (ν : Measure K) [ν.IsAddHaarMeasure] (χ : K →*₀ ℝ≥0) (hχ : Continuous χ)
    (hscale : ∀ x : K, x ≠ 0 → ν.map (fun y => x * y) = (χ x)⁻¹ • ν)
    (w : (b : ℕ) → ℂ → Sq[b] → ℂ) (g : ℕ → ℂ → ℂ)
    (hw : ∀ b z, 0 < z.re → Measurable (w b z) ∧
      Continuous (fun A => ‖w b z A‖) ∧ ∀ A, A.det = 0 → w b z A = 0)
    (hsquare : ∀ (b : ℕ), 0 < b → ∀ (μ : Measure (Sq[b])) [μ.IsAddHaarMeasure]
      (F : ℂ → Sq[b] → ℂ), (∀ u, ContDiff ℝ ∞ (F u)) →
      Continuous (fun p : ℂ × Sq[b] => F p.1 p.2) →
      (∀ A, Differentiable ℂ (fun u => F u A)) →
      (∃ S : Set (Sq[b]), IsCompact S ∧ ∀ u A, A ∉ S → F u A = 0) →
      ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ u z, 0 < z.re →
        H (u, z) = g b z * ∫ A, F u A * w b z A ∂μ) :
    RectangularDeterminantTestFamilyFor χ w g := by
  intro b a hb μ _ ρ _ _ Φ hΦ hhol ⟨S, hS, hzero⟩
  let F (u : ℂ) (A : Sq[b]) := ∫ Y, Φ (u, A, Y) ∂ρ
  have hρ : IsFiniteMeasureOnCompacts ρ := inferInstance
  obtain ⟨hsm, hd, hF0⟩ := @compactFiberIntegral (Sq[b]) (Rect[b,a])
    _ _ _ _ _ _ _ (rectangularTestMatrixBorel b a) ρ hρ Φ hΦ hhol S hS hzero
  obtain ⟨H, hH, hvalue⟩ := hsquare b hb μ F
    (fun u => hsm.comp (contDiff_const.prodMk contDiff_id)) hsm.continuous hd
    ⟨Prod.fst '' S, hS.image continuous_fst, hF0⟩
  refine ⟨H, hH, fun u z hz => ?_⟩
  obtain ⟨hwm, hwn, hw0⟩ := hw b z hz
  have hc : Continuous (fun p : Sq[b] × Rect[b,a] => Φ (u, p)) :=
    hΦ.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hi, hI⟩ := integral_weightedTest ν χ hχ hscale μ ρ
    (fun p => Φ (u, p)) (w b z) hc (HasCompactSupport.intro hS (hzero u)) hwm hwn hw0
  exact ⟨hi, by rw [hvalue u z hz, hI]⟩

end MatrixIntegrals

/-- The real sign and complex angular determinant cases of rectangular
test-family continuation. -/
def RectangularDeterminantTestFamilyStatement : Prop :=
  (∀ e : Fin 2, RectangularDeterminantTestFamilyFor (K := ℝ) nnnormHom
    (fun _ z A => realDeterminantWeight e z A)
    (fun b z => ∏ j : Fin b, (Gammaℝ (z + ((j : ℕ) : ℂ) + 1 + (e.val : ℂ)))⁻¹)) ∧
  (∀ m : ℤ, RectangularDeterminantTestFamilyFor (K := ℂ) complexAbsHom
    (fun _ z A => additiveWeight m (z + 1) A.det)
    (fun b z => ∏ j : Fin b, gammaNormalizer m (z + ((j : ℕ) : ℂ) + 1)))

theorem rectangularDeterminantTestFamily : RectangularDeterminantTestFamilyStatement := by
  constructor
  · intro e
    apply rectangularDeterminantTestFamily_of_square (volume : Measure ℝ) nnnormHom continuous_nnnorm
    · intro t ht
      change (volume : Measure ℝ).map (fun x => t • x) = ‖t‖₊⁻¹ • volume
      rw [Measure.map_addHaar_smul volume ht, Module.finrank_self, pow_one, abs_inv]
      rw [← Real.norm_eq_abs, ← coe_nnnorm, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
      rfl
    · intro b z hz
      have hdet : Continuous (fun X : Matrix (Fin b) (Fin b) ℝ => X.det) :=
        continuous_id.matrix_det
      refine ⟨?_, ?_, fun A hA => by simp [realDeterminantWeight, hA]⟩
      · unfold realDeterminantWeight
        refine Measurable.ite (hdet.measurable (measurableSet_singleton 0)) measurable_const ?_
        unfold Archimedean.RealJacquetFrobenius.charFun
        fun_prop
      · have he (A : Matrix (Fin b) (Fin b) ℝ) :
            ‖realDeterminantWeight e z A‖ = |A.det| ^ z.re := by
          by_cases hA : A.det = 0
          · simp [realDeterminantWeight, hA, Real.zero_rpow hz.ne']
          rw [realDeterminantWeight, ite_eq_right hA, Archimedean.RealJacquetFrobenius.charFun, norm_mul,
            norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_abs,
            div_self (abs_ne_zero.mpr hA), one_pow, one_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hA)]
        simp_rw [he]
        exact hdet.abs.rpow_const (fun _ => Or.inr hz.le)
    · intro b hb μ _ F hsm hc hd hs
      obtain ⟨H, hH, hvalue⟩ := realDeterminantTestFamily b hb μ F e hsm hc hd hs
      exact ⟨H, hH, fun u z hz => (hvalue u z hz).2⟩
  · intro m
    apply rectangularDeterminantTestFamily_of_square (volume : Measure ℂ) complexAbsHom
      continuous_complexAbsHom (fun t ht => map_complex_mul_volume ht)
    · intro b z hz
      have hdet : Continuous (fun X : Matrix (Fin b) (Fin b) ℂ => X.det) :=
        continuous_id.matrix_det
      refine ⟨(measurable_additiveWeight m (z + 1)).comp hdet.measurable, ?_,
        fun A hA => by simp [additiveWeight, hA]⟩
      have he (A : Matrix (Fin b) (Fin b) ℂ) :
          ‖additiveWeight m (z + 1) A.det‖ = ‖A.det‖ ^ (2 * z.re) := by
        by_cases hA : A.det = 0
        · simp [additiveWeight, hA, Real.zero_rpow (by positivity : 2 * z.re ≠ 0)]
        rw [norm_additiveWeight hA]
        simp only [Complex.add_re, Complex.one_re]
        rw [show 2 * (z.re + 1) - 2 = 2 * z.re by ring]
      simp_rw [he]
      exact hdet.norm.rpow_const (fun _ => Or.inr (by positivity))
    · intro b hb μ _ F hsm hc hd hs
      obtain ⟨H, hH, hvalue⟩ := complexDeterminantTestFamily b hb μ F m hsm hc hd hs
      exact ⟨H, hH, fun u z hz => (hvalue u z hz).2⟩

end Langlands.GodementJacquet
