import Langlands.Analysis.SeveralComplex.CompactlySupportedIntegralContinuation
import Langlands.Representation.GodementJacquet.RealDeterminantContinuation

/-!
# Real determinant distributions on holomorphic families of tests

The consecutive reciprocal real Gamma factors continue the determinant integral
jointly in the determinant exponent and the parameter of a smooth test family
with a common compact support.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology
open scoped ContDiff Matrix.Norms.Operator SchwartzMap

namespace Langlands.GodementJacquet

open Langlands.Analysis.SeveralComplex
open Langlands.Archimedean
open Complex (Gammaℝ)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

private def rightHalf : Set ℂ := {z | 0 < z.re}

private def testKernel (Φ : ℂ → Mat → ℂ) (e : Fin 2) (p : ℂ × ℂ) (X : Mat) : ℂ :=
  Φ p.1 X * realDeterminantWeight e p.2 X

/-- The real determinant integral of a holomorphic smooth test family with a
common compact support has a jointly entire Gamma-normalized continuation. -/
def RealDeterminantTestFamilyStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (μ : Measure (Matrix (Fin n) (Fin n) ℝ)) [μ.IsAddHaarMeasure]
    (Φ : ℂ → Matrix (Fin n) (Fin n) ℝ → ℂ) (e : Fin 2),
    (∀ u, ContDiff ℝ ∞ (Φ u)) →
    Continuous (fun q : ℂ × Matrix (Fin n) (Fin n) ℝ => Φ q.1 q.2) →
    (∀ X, Differentiable ℂ (fun u => Φ u X)) →
    (∃ K : Set (Matrix (Fin n) (Fin n) ℝ), IsCompact K ∧ ∀ u X, X ∉ K → Φ u X = 0) →
    ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ u z, 0 < z.re →
      Integrable (fun X => Φ u X * realDeterminantWeight e z X) μ ∧
      H (u, z) = (∏ j : Fin n, (Gammaℝ (z + ((j : ℕ) : ℂ) + 1 + (e.val : ℂ)))⁻¹) *
        ∫ X, Φ u X * realDeterminantWeight e z X ∂μ

private theorem continuous_det : Continuous (fun X : Mat => X.det) :=
  (RealPrincipalSeriesDuality.contDiff_det (n := n) ∞).continuous

private theorem norm_testKernel (Φ : ℂ → Mat → ℂ) (e : Fin 2) (p : ℂ × ℂ) (X : Mat)
    (hp : p.2 ∈ rightHalf) :
    ‖testKernel Φ e p X‖ = ‖Φ p.1 X‖ * |X.det| ^ p.2.re := by
  have hz : 0 < p.2.re := hp
  rw [testKernel, norm_mul]
  by_cases hdet : X.det = 0
  · simp [realDeterminantWeight, hdet, Real.zero_rpow hz.ne']
  rw [realDeterminantWeight, ite_eq_right hdet, RealJacquetFrobenius.charFun, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_abs,
    div_self (abs_ne_zero.mpr hdet), one_pow, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hdet)]

private theorem continuousOn_norm_testKernel (Φ : ℂ → Mat → ℂ) (e : Fin 2)
    (hΦ : Continuous (fun q : ℂ × Mat => Φ q.1 q.2)) :
    ContinuousOn (fun q : (ℂ × ℂ) × Mat => ‖testKernel Φ e q.1 q.2‖)
      ((univ ×ˢ rightHalf) ×ˢ univ) := by
  have hdet := continuous_det (n := n)
  have hmap : Continuous (fun q : (ℂ × ℂ) × Mat => (|q.2.det|, q.1.2.re)) := by
    fun_prop
  apply ContinuousOn.congr
    (f := fun q : (ℂ × ℂ) × Mat => ‖Φ q.1.1 q.2‖ * |q.2.det| ^ q.1.2.re)
  · intro q hq
    have hz : 0 < q.1.2.re := hq.1.2
    apply ContinuousAt.continuousWithinAt
    have hrpow : ContinuousAt (fun w : ℝ × ℝ => w.1 ^ w.2) (|q.2.det|, q.1.2.re) :=
      Real.continuousAt_rpow_of_pos _ hz
    exact ((hΦ.comp (continuous_fst.fst.prodMk continuous_snd)).norm.continuousAt).mul
      (hrpow.comp (f := fun w : (ℂ × ℂ) × Mat => (|w.2.det|, w.1.2.re))
        (x := q) hmap.continuousAt)
  · exact fun q hq => norm_testKernel Φ e q.1 q.2 hq.1.2

private theorem measurable_realDeterminantWeight (e : Fin 2) (z : ℂ) :
    Measurable (realDeterminantWeight (n := n) e z) := by
  have hdet := (continuous_det (n := n)).measurable
  unfold realDeterminantWeight
  refine Measurable.ite (hdet (measurableSet_singleton 0)) measurable_const ?_
  unfold RealJacquetFrobenius.charFun
  fun_prop

private theorem differentiable_testKernel (Φ : ℂ → Mat → ℂ) (e : Fin 2)
    (hΦ : ∀ X, Differentiable ℂ (fun u => Φ u X)) (X : Mat) :
    Differentiable ℂ (fun p => testKernel Φ e p X) := by
  unfold testKernel
  apply ((hΦ X).comp differentiable_fst).mul
  by_cases hdet : X.det = 0
  · simp [realDeterminantWeight, hdet]
  have habs : (↑|X.det| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hdet)
  simp only [realDeterminantWeight, ite_eq_right hdet, RealJacquetFrobenius.charFun,
    Complex.cpow_def_of_ne_zero habs]
  fun_prop

theorem realDeterminantTestFamily : RealDeterminantTestFamilyStatement := by
  intro n hn μ _ Φ e hsm hΦ hhol ⟨K, hK, hzero⟩
  let schwartz (u : ℂ) : 𝓢(Matrix (Fin n) (Fin n) ℝ, ℂ) :=
    (HasCompactSupport.intro hK (hzero u)).toSchwartzMap (hsm u)
  choose H hH hvalue using fun u => realDeterminantContinuation n hn μ (schwartz u) e
  refine ⟨fun p => H p.1 p.2, ?_, fun u z hz => hvalue u z hz⟩
  let F (p : ℂ × ℂ) :=
    (∏ j : Fin n, (Gammaℝ (p.2 + ((j : ℕ) : ℂ) + 1 + (e.val : ℂ)))⁻¹) *
      ∫ X, testKernel Φ e p X ∂μ
  refine differentiable_of_entireSlices F H 0 ?_ hH (fun u z hz => (hvalue u z hz).2)
  apply DifferentiableOn.mul
  · have hg : Differentiable ℂ (fun z : ℂ => ∏ j : Fin n,
        (Gammaℝ (z + ((j : ℕ) : ℂ) + 1 + (e.val : ℂ)))⁻¹) :=
      Differentiable.fun_finsetProd fun j _ =>
        Complex.differentiable_Gammaℝ_inv.comp (by fun_prop)
    exact (hg.comp differentiable_snd).differentiableOn
  · refine differentiableOn_integral_of_commonCompactSupport μ (testKernel Φ e)
      (isOpen_univ.prod (isOpen_lt continuous_const Complex.continuous_re))
      (fun X => (differentiable_testKernel Φ e hhol X).differentiableOn) ?_
      (continuousOn_norm_testKernel Φ e hΦ) hK ?_
    · intro p _
      have htest : Continuous (Φ p.1) :=
        hΦ.comp (continuous_const.prodMk continuous_id)
      exact (htest.measurable.mul (measurable_realDeterminantWeight e p.2)).aestronglyMeasurable
    · intro p _ X hX
      simp [testKernel, hzero p.1 X hX]

/-- Multiplying a smooth compact test by `exp (u * L X)` gives a holomorphic test
family with the same common support. -/
theorem realDeterminantExponentialTestFamily {μ : Measure Mat} [μ.IsAddHaarMeasure]
    (hn : 0 < n) (Φ L : Mat → ℂ) (e : Fin 2)
    (hΦ : ContDiff ℝ ∞ Φ) (hL : ContDiff ℝ ∞ L) (hcomp : HasCompactSupport Φ) :
    ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ u z, 0 < z.re →
      Integrable (fun X => Φ X * Complex.exp (u * L X) * realDeterminantWeight e z X) μ ∧
      H (u, z) = (∏ j : Fin n, (Gammaℝ (z + ((j : ℕ) : ℂ) + 1 + (e.val : ℂ)))⁻¹) *
        ∫ X, Φ X * Complex.exp (u * L X) * realDeterminantWeight e z X ∂μ := by
  let family (u : ℂ) (X : Mat) := Φ X * Complex.exp (u * L X)
  have hΦc := hΦ.continuous
  have hLc := hL.continuous
  apply realDeterminantTestFamily n hn μ family e
  · intro u
    unfold family
    fun_prop
  · unfold family
    fun_prop
  · intro X
    unfold family
    fun_prop
  · refine ⟨tsupport Φ, hcomp, fun u X hX => ?_⟩
    simp [family, image_eq_zero_of_notMem_tsupport hX]

end Langlands.GodementJacquet
