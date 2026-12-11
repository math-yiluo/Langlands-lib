import Langlands.Algebra.RealAdjointDisplacementInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The constant Jacobian of the adjoint displacement -/

noncomputable section

open Filter Module MeasureTheory Set
open scoped ContDiff Topology
open Langlands.Algebra

set_option autoImplicit false

namespace Langlands.Geometry.Manifold

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  (N : LieSubalgebra ℝ L)

local notation "P" => N.toSubmodule

variable {a h : L} (ha : ∀ x ∈ N, ⁅a, x⁆ ∈ N) (hh : ∀ x ∈ N, ⁅h, x⁆ ∈ N)

/-- The absolute determinant of the restricted adjoint of the normalizing
element. -/
def realAdjointDisplacementJacobian : ℝ :=
  |(realAdjointNormalizerAction N hh).det|

variable {ι : Type*} [Fintype ι] (b : Basis ι ℝ N.toSubmodule) (c : ι → ℝ)
  (hc : ∀ i, 0 < c i)
  (hb : ∀ i, realAdjointNormalizerAction N ha (b i) = c i • b i)
  (hah : ⁅a, h⁆ = 0)

include ha b c hc hb hah

/-- The determinant of the displacement differential is constant under
contraction and equals the determinant at zero. -/
theorem det_fderiv_realAdjointExponentialDisplacement (x : P) :
    (fderiv ℝ (realAdjointExponentialDisplacement N hh) x).det =
      (-realAdjointNormalizerAction N hh).det := by
  let F := realAdjointExponentialDisplacement N hh
  let g (t : ℝ) := realAdjointNormalizerFlow N ha t
  obtain ⟨hF, hF'⟩ := contDiff_hasFDerivAt_realAdjointExponentialDisplacement N hh
  have hg (t : ℝ) : (fderiv ℝ F (g t x)).det = (fderiv ℝ F x).det := by
    let B : P →L[ℝ] P := g t
    have heq : F ∘ B = B ∘ F :=
      funext (realAdjointExponentialDisplacement_normalizerFlow N ha hh hah t)
    have h₁ := ((hF.differentiable (by simp) (B x)).hasFDerivAt.comp x B.hasFDerivAt).fderiv
    have h₂ := (B.hasFDerivAt.comp x ((hF.differentiable (by simp) x).hasFDerivAt)).fderiv
    have hD : (fderiv ℝ F (B x)).comp B = B.comp (fderiv ℝ F x) := by
      rw [← h₁, heq, h₂]
    have hdet := congrArg ContinuousLinearMap.det hD
    change LinearMap.det ((fderiv ℝ F (B x)).toLinearMap.comp B.toLinearMap) =
      LinearMap.det (B.toLinearMap.comp (fderiv ℝ F x).toLinearMap) at hdet
    rw [LinearMap.det_comp, LinearMap.det_comp] at hdet
    have hB : B.det ≠ 0 := (g t).toLinearEquiv.isUnit_det'.ne_zero
    exact mul_right_cancel₀ hB (hdet.trans (mul_comm _ _))
  have hlim (x : P) : Tendsto (fun t : ℝ ↦ g (-t) x) atTop (𝓝 0) :=
    tendsto_realAdjointNormalizerFlow_neg N ha b c hc hb x
  have hdetCont : Continuous (fun x ↦ (fderiv ℝ F x).det) :=
    ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp))
  have hlim' : Tendsto (fun t : ℝ ↦ (fderiv ℝ F (g (-t) x)).det) atTop
      (𝓝 (fderiv ℝ F 0).det) := hdetCont.continuousAt.tendsto.comp (hlim x)
  have hzero : (fderiv ℝ F x).det = (fderiv ℝ F 0).det := by
    simpa only [Function.comp_apply, hg, tendsto_const_nhds_iff] using hlim'
  exact hzero.trans (congrArg ContinuousLinearMap.det hF'.fderiv)

theorem abs_det_fderiv_realAdjointExponentialDisplacement (x : P) :
    |(fderiv ℝ (realAdjointExponentialDisplacement N hh) x).det| =
      realAdjointDisplacementJacobian N hh := by
  rw [det_fderiv_realAdjointExponentialDisplacement N ha hh b c hc hb hah, ← neg_one_smul ℝ]
  change |LinearMap.det ((-1 : ℝ) • (realAdjointNormalizerAction N hh).toLinearMap)| =
    |LinearMap.det (realAdjointNormalizerAction N hh).toLinearMap|
  rw [LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Change of variables by the adjoint exponential displacement for a
Lebesgue measure on the subalgebra. -/
theorem integral_realAdjointExponentialDisplacement [MeasurableSpace P] [BorelSpace P]
    (hInv : IsUnit (realAdjointNormalizerAction N hh)) (μ : Measure P) [μ.IsAddHaarMeasure]
    (f : P → ℂ) :
    (∫ y, f y ∂μ) = realAdjointDisplacementJacobian N hh •
      ∫ x, f (realAdjointExponentialDisplacement N hh x) ∂μ := by
  let F := realAdjointExponentialDisplacement N hh
  obtain ⟨e, he, _⟩ := exists_homeomorph_realAdjointExponentialDisplacement N ha hh
    b c hc hb hah hInv
  have hi : Function.Injective F := by simpa only [he] using e.injective
  have hs : Function.Surjective F := by simpa only [he] using e.surjective
  have hF : ContDiff ℝ ∞ F := (contDiff_hasFDerivAt_realAdjointExponentialDisplacement N hh).1
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul μ (s := univ)
    MeasurableSet.univ
    (fun x _ ↦ ((hF.differentiable (by simp) x).hasFDerivAt).hasFDerivWithinAt) hi.injOn f
  rw [image_univ, hs.range_eq, setIntegral_univ, setIntegral_univ] at hchange
  have hAbs (x : P) : |(fderiv ℝ F x).det| = realAdjointDisplacementJacobian N hh :=
    abs_det_fderiv_realAdjointExponentialDisplacement N ha hh b c hc hb hah x
  calc
    _ = ∫ x, |(fderiv ℝ F x).det| • f (F x) ∂μ := hchange
    _ = ∫ x, realAdjointDisplacementJacobian N hh • f (F x) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ congrArg (fun r : ℝ ↦ r • f (F x)) (hAbs x))
    _ = _ := integral_smul _ _

end Langlands.Geometry.Manifold
