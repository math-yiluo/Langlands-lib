import Langlands.Analysis.QuadraticComparison
import Langlands.Analysis.ReflectionGaussian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Quadratic integrals weighted by a reflection discriminant -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open MeasureTheory Filter Module
open scoped ContDiff Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a f : E → ℂ} {L : List E}

theorem directionWord.cons (v : E) (L : List E) (a : E → ℂ) :
    directionWord (v :: L) a = fun x => lineDeriv ℝ (directionWord L a) x v := rfl

theorem directionWord.append (L M : List E) (a : E → ℂ) :
    directionWord (L ++ M) a = directionWord L (directionWord M a) := by
  simp [directionWord]

theorem directionWord.congr {x : E} (h : a =ᶠ[𝓝 x] f) (L : List E) :
    directionWord L a =ᶠ[𝓝 x] directionWord L f := by
  induction L with
  | nil => exact h
  | cons v L ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    exact (show directionWord L a =ᶠ[𝓝 y] directionWord L f from hy).lineDeriv_eq

private theorem line_eq (ha : ContDiff ℝ ∞ a) (v : E) :
    (fun x => lineDeriv ℝ a x v) = (fun x => fderiv ℝ a x v) := by
  funext x
  exact ((ha.differentiable (by simp)) x).lineDeriv_eq_fderiv

theorem directionWord.smooth (ha : ContDiff ℝ ∞ a) (L : List E) :
    ContDiff ℝ ∞ (directionWord L a) := by
  induction L with
  | nil => exact ha
  | cons v L ih =>
    rw [cons, line_eq ih]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem directionWord.compact (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (L : List E) :
    HasCompactSupport (directionWord L a) := by
  induction L with
  | nil => exact hc
  | cons v L ih =>
    rw [cons, line_eq (smooth ha L)]
    exact ih.fderiv_apply ℝ v

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem integrate_line (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (v : E) :
    (∫ x, lineDeriv ℝ f x v * a x ∂μ) = - ∫ x, f x * lineDeriv ℝ a x v ∂μ := by
  simp_rw [show ∀ x, lineDeriv ℝ f x v = fderiv ℝ f x v from congrFun (line_eq hf v),
    show ∀ x, lineDeriv ℝ a x v = fderiv ℝ a x v from congrFun (line_eq ha v)]
  have cf : Continuous (fun x => fderiv ℝ f x v) :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have ca : Continuous (fun x => fderiv ℝ a x v) :=
    ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := f) (g := a) (v := v)
    ((cf.mul ha.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul ca).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left)
    ((hf.continuous.mul ha.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => ha.differentiable (by simp) x)
  rw [h, neg_neg]

theorem directionWord.integral (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (L : List E) :
    (∫ x, directionWord L f x * a x ∂μ) =
      (-1 : ℂ)^L.length * ∫ x, f x * directionWord L.reverse a x ∂μ := by
  induction L generalizing a with
  | nil => simp [directionWord]
  | cons v L ih =>
    rw [cons, integrate_line μ (smooth hf L) ha hc v, List.reverse_cons, append]
    erw [
      ih (a := directionWord [v] a) (smooth ha _) (compact ha hc _), List.length_cons,
      pow_succ]
    ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem quadratic_smooth (B : LinearMap.BilinForm ℝ E) (z : ℂ) :
    ContDiff ℝ ∞ (fun x => Complex.exp (z * (B x x : ℂ))) := by
  have h : ContDiff ℝ ∞ (fun x => B x x) :=
    B.toContinuousBilinearMap.contDiff.clm_apply contDiff_id
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp

/-- Multiply an amplitude by the product of the linear forms dual to the
listed directions. -/
def reflectionAmplitude (B : LinearMap.BilinForm ℝ E) (L : List E) (a : E → ℂ) (x : E) : ℂ :=
  (L.map fun v => (B v x : ℂ)).prod * a x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem IsReflectionList.reverse {B : LinearMap.BilinForm ℝ E} (h : IsReflectionList B L) :
    IsReflectionList B L.reverse := by
  simpa only [IsReflectionList, List.nodup_reverse, List.mem_reverse] using h

private theorem integral_gaussian (hg : ReflectionGaussianStatement.{u})
    (B : LinearMap.BilinForm ℝ E) (hs : B.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hL : IsReflectionList B L) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (z : ℂ) :
    (2*z)^L.length * (∫ x, Complex.exp (z * (B x x : ℂ)) * reflectionAmplitude B L a x ∂μ) =
      (-1 : ℂ)^L.length * ∫ x, Complex.exp (z * (B x x : ℂ)) * directionWord L a x ∂μ := by
  have h := directionWord.integral μ (quadratic_smooth B z) ha hc L.reverse
  simp only [List.reverse_reverse, List.length_reverse] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hg E B hs hp _ hL.reverse z x, List.length_reverse, List.map_reverse,
    List.prod_reverse, reflectionAmplitude]
  ring

theorem quadraticNormalize_reflection (hg : ReflectionGaussianStatement.{u})
    (B : LinearMap.BilinForm ℝ E) (hs : B.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hL : IsReflectionList B L) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (s : ℝ) :
    quadraticNormalize (2 * L.length + finrank ℝ E)
        (quadraticIntegral μ B (reflectionAmplitude B L a)) s =
      ((-1 : ℂ) ^ L.length / (2 * Complex.I)^L.length) *
        quadraticNormalize (finrank ℝ E) (quadraticIntegral μ B (directionWord L a)) s := by
  have h := integral_gaussian μ hg B hs hp hL ha hc (Complex.I / (s : ℂ)^2)
  have he (x : E) : Complex.I * ((B x x / s^2 : ℝ) : ℂ) =
      Complex.I / (s : ℂ)^2 * (B x x : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, div_mul_eq_mul_div, mul_div_assoc]
  simp only [quadraticNormalize, quadraticIntegral, he, pow_add]
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _
    (mul_ne_zero (by norm_num) Complex.I_ne_zero))]
  rw [← mul_div_assoc, div_pow, div_eq_mul_inv, ← inv_pow, ← inv_pow, ← pow_mul] at h
  linear_combination ((s : ℂ)⁻¹ ^ finrank ℝ E) * h

/-- The extra power in the normalization is twice the number of walls. The
limit only uses the germ of the amplitude at zero. -/
theorem quadraticReflection_limit (hp : QuadraticStationaryPhaseStatement.{u})
    (hg : ReflectionGaussianStatement.{u}) (B : LinearMap.BilinForm ℝ E)
    (hs : B.IsSymm) (hb : ∀ v, v ≠ 0 → 0 < B v v) (hL : IsReflectionList B L) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a f : E → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a → a =ᶠ[𝓝 0] f →
      Tendsto (quadraticNormalize (2 * L.length + finrank ℝ E)
        (quadraticIntegral μ B (reflectionAmplitude B L a))) (𝓝[>] 0)
        (𝓝 (c * directionWord L f 0)) := by
  have hn : B.Nondegenerate := by
    constructor <;> intro x hx <;> by_contra h <;> exact (hb x h).ne' (hx x)
  obtain ⟨c,hc,h⟩ := hp E μ B hs hn
  let d := (-1 : ℂ) ^ L.length / (2 * Complex.I)^L.length
  have hd : d ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero))
  refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
  intro a f ha hca haf
  rw [← (directionWord.congr haf L).eq_of_nhds, mul_assoc]
  apply ((h _ (directionWord.smooth ha L) (directionWord.compact ha hca L)).const_mul d).congr'
  filter_upwards [self_mem_nhdsWithin] with s hpos
  rw [quadraticNormalize_reflection μ hg B hs hb hL ha hca]
  have he := quadraticNormalize_integral μ B (directionWord L a) 0 (show 0 < s from hpos)
  rw [zero_add, pow_zero, one_mul] at he
  exact congrArg (d * ·) he.symm

end Langlands.Analysis
