import Langlands.Analysis.ComplexSpectralCauchyIntegral
import Langlands.Global.GeneralLinearResidualSingletonBallShift

/-! # The quadratic resolvent on the horizontal edges of a singleton shift -/

noncomputable section

open Complex Filter Langlands.Analysis MeasureTheory Metric Set Submodule
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k : ℕ} {m d : Fin k → ℕ}

/-- Sum of the squares of the block parameters along the centre line, including
the fixed real exponent within each interval. -/
def intervalLineQuadraticParameter (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (u w : IntervalCentreEuclideanSpace m d) (ζ : ℂ) : ℂ :=
  ∑ i, ∑ j : Fin (m i), (intervalCentreLine hm x u w ζ i + intervalExponent (m i) j) ^ 2

theorem re_intervalLineQuadraticParameter (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    (u w : IntervalCentreEuclideanSpace m d) (r h : ℝ) :
    (intervalLineQuadraticParameter hm x u w (r + h * I)).re =
      ‖intervalCentreEuclideanEquiv m d hm x + r • u‖ ^ 2 - ‖w + h • u‖ ^ 2 +
        ∑ i, ∑ j : Fin (m i), (intervalExponent (m i) j) ^ 2 := by
  let e := intervalCentreEuclideanEquiv m d hm
  let xr := x + r • e.symm u
  let y := e.symm w + h • e.symm u
  have hx : e xr = e x + r • u := by simp [xr]
  have hy : e y = w + h • u := by simp [y]
  change _ = ‖e x + r • u‖ ^ 2 - ‖w + h • u‖ ^ 2 + _
  rw [← hx, ← hy]
  dsimp only [e]
  rw [norm_sq_intervalCentreEuclideanEquiv, norm_sq_intervalCentreEuclideanEquiv]
  have hcoord (i : Fin k) (j : Fin (m i)) :
      ((intervalCentreLine hm x u w (r + h * I) i + intervalExponent (m i) j) ^ 2).re =
        xr.val i ^ 2 - y.val i ^ 2 + (2 * xr.val i) * intervalExponent (m i) j +
          intervalExponent (m i) j ^ 2 := by
    rw [pow_two, Complex.mul_re]
    simp [intervalCentreLine, xr, y, e, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have hblock (i : Fin k) :
      (∑ j : Fin (m i),
        ((intervalCentreLine hm x u w (r + h * I) i + intervalExponent (m i) j) ^ 2).re) =
        (m i : ℝ) * xr.val i ^ 2 - (m i : ℝ) * y.val i ^ 2 +
          ∑ j : Fin (m i), intervalExponent (m i) j ^ 2 := by
    simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_intervalExponent, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp_rw [intervalLineQuadraticParameter, Complex.re_sum, hblock,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem continuous_intervalLineQuadraticParameter (hm : ∀ i, 0 < m i)
    (x : IntervalCentreSpace m d) (u : IntervalCentreEuclideanSpace m d) :
    Continuous (fun q : IntervalCentreEuclideanSpace m d × ℂ =>
      intervalLineQuadraticParameter hm x u q.1 q.2) := by
  let e := intervalCentreEuclideanEquiv m d hm
  have he (i : Fin k) : Continuous (fun w : IntervalCentreEuclideanSpace m d =>
      ((e.symm w).val i : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp
      (continuous_subtype_val.comp e.symm.toLinearMap.continuous_of_finiteDimensional))
  unfold intervalLineQuadraticParameter
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
  unfold intervalCentreLine
  exact (((continuous_const.add ((he i).comp continuous_fst |>.mul_const I)).add
    (continuous_snd.mul_const _)).add_const _).pow _

/-- The quadratic resolvent makes either horizontal edge integral holomorphic to the
right of the squared real-parameter bound minus the squared cutoff radius.
The sign `ε` selects the upper or lower edge. -/
theorem differentiableOn_singletonHorizontalResolvent (hm : ∀ i, 0 < m i)
    (x : IntervalCentreSpace m d) {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) {b a : ℝ} (hba : b ≤ a) {ε : ℝ} (hε : ε ^ 2 = 1)
    (F : (ℝ ∙ u)ᗮ → ℂ → ℂ) :
    let H := fun w : (ℝ ∙ u)ᗮ => ε * √(R ^ 2 - ‖w‖ ^ 2)
    let μ := (volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)).prod
      (volume.restrict (Ioc b a))
    let B := (‖intervalCentreEuclideanEquiv m d hm x‖ + max |b| |a|) ^ 2 +
      (∑ i, ∑ j : Fin (m i), intervalExponent (m i) j ^ 2) - R ^ 2
    Integrable (fun q : (ℝ ∙ u)ᗮ × ℝ => F q.1 (q.2 + H q.1 * I)) μ →
    DifferentiableOn ℂ (fun z =>
      ∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R,
        horizontalSegmentIntegral
          (fun ζ => F w ζ / (z - intervalLineQuadraticParameter hm x u w ζ)) b a (H w))
      {z | B < z.re} := by
  intro H μ B hF
  let ζ := fun q : (ℝ ∙ u)ᗮ × ℝ => (q.2 : ℂ) + H q.1 * I
  let p := fun q : (ℝ ∙ u)ᗮ × ℝ => intervalLineQuadraticParameter hm x u q.1 (ζ q)
  have hH : Continuous H :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))
  have hζ : Continuous ζ :=
    (Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp (hH.comp continuous_fst)).mul_const I)
  have hp : Measurable p :=
    ((continuous_intervalLineQuadraticParameter hm x u).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk hζ)).measurable
  have hB : ∀ᵐ q ∂μ, (p q).re ≤ B := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (isClosed_closedBall.measurableSet.prod measurableSet_Ioc)]
      with q hq
    have hw : ‖q.1‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using! hq.1
    have hsqrt : 0 ≤ R ^ 2 - ‖q.1‖ ^ 2 :=
      sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hR).mpr hw)
    have him : ‖(q.1 : IntervalCentreEuclideanSpace m d) + H q.1 • u‖ ^ 2 = R ^ 2 := by
      change ‖unitLineIsometry u hu (WithLp.toLp 2 (q.1, H q.1))‖ ^ 2 = _
      rw [LinearIsometryEquiv.norm_map]
      calc
        _ = ‖q.1‖ ^ 2 + ‖H q.1‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
        _ = _ := by
          simp only [H, Real.norm_eq_abs, sq_abs, mul_pow, hε, one_mul, Real.sq_sqrt hsqrt]
          ring
    have hr : |q.2| ≤ max |b| |a| :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le b).trans hq.2.1.le), hq.2.2.trans ((le_abs_self a).trans (le_max_right _ _))⟩
    have hre : ‖intervalCentreEuclideanEquiv m d hm x + q.2 • u‖ ≤
        ‖intervalCentreEuclideanEquiv m d hm x‖ + max |b| |a| := by
      refine (norm_add_le _ _).trans ?_
      simpa only [norm_smul, hu, mul_one, Real.norm_eq_abs] using add_le_add le_rfl hr
    have hreSq := (sq_le_sq₀ (norm_nonneg
      (intervalCentreEuclideanEquiv m d hm x + q.2 • u))
      (by positivity : 0 ≤ ‖intervalCentreEuclideanEquiv m d hm x‖ + max |b| |a|)).mpr hre
    dsimp only [p, ζ, B]
    rw [re_intervalLineQuadraticParameter, him]
    linarith
  refine (differentiableOn_complexSpectralCauchyIntegral hp hF hB).congr ?_
  intro z hz
  rw [complexSpectralCauchyIntegral,
    integral_prod _ (integrable_complexSpectralCauchyIntegrand hp hF hB hz)]
  simp only [horizontalSegmentIntegral, intervalIntegral.integral_of_le hba, ζ, p]

end Langlands.Global.GeneralLinearResidual
