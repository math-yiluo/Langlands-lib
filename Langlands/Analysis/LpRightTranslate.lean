import Langlands.Analysis.LpLimitNorm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Lᵖ estimates for averages and derivatives of right translates -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

namespace Langlands.Analysis

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {μ : Measure G} [μ.IsMulRightInvariant] {p : ℝ} {f h : G → ℂ}

theorem lpNorm_mul_right (hf : MemLp f (.ofReal p) μ) (a : G) :
    lpNorm (fun x => f (x * a)) (.ofReal p) μ = lpNorm f (.ofReal p) μ := by
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
    (measurePreserving_mul_right μ a))

variable [SFinite μ]

/-- A function dominated by an average of absolute values of right translates
has the corresponding bound in every finite Lᵖ space with p ≥ 1. -/
theorem lpNorm_le_of_rightAverage {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (a : S → G) (ha : Measurable a)
    (hp : 1 ≤ p) (hm : Measurable f) (hf : MemLp f (.ofReal p) μ)
    (hh : MemLp h (.ofReal p) μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖h x‖ ≤ C * ∫ s, ‖f (x * a s)‖ ∂ν) :
    lpNorm h (.ofReal p) μ ≤ C * lpNorm f (.ofReal p) μ := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hi {u : G → ℂ} (hu : MemLp u (.ofReal p) μ) : Integrable (fun x => ‖u x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp'.le] using
      hu.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  let F (x : G) (s : S) := ‖f (x * a s)‖ ^ p
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff' (by
      exact ((hm.comp (measurable_fst.mul (ha.comp measurable_snd))).norm.pow_const p).aestronglyMeasurable
      : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))).mpr
    constructor
    · exact Eventually.of_forall fun s => (measurePreserving_mul_right μ (a s)).integrable_comp_of_integrable (hi hf)
    · have he (s : S) : (∫ x, ‖F x s‖ ∂μ) = ∫ x, ‖‖f x‖ ^ p‖ ∂μ :=
        integral_mul_right_eq_self (fun x => ‖‖f x‖ ^ p‖) (a s)
      simp only [Function.uncurry_apply_pair, he]
      exact integrable_const _
  rw [← Real.rpow_le_rpow_iff lpNorm_nonneg (mul_nonneg hC lpNorm_nonneg) hp',
    Real.mul_rpow hC lpNorm_nonneg, lpNorm_rpow_eq_integral hp' hh, lpNorm_rpow_eq_integral hp' hf]
  calc
    _ ≤ ∫ x, C ^ p * ∫ s, F x s ∂ν ∂μ := by
      apply integral_mono_ae (hi hh) (hF.integral_prod_left.const_mul _)
      filter_upwards [hF.prod_right_ae] with x hx
      refine (Real.rpow_le_rpow (norm_nonneg _) (hb x) hp'.le).trans ?_
      rw [Real.mul_rpow hC (integral_nonneg fun _ => norm_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hC _)
      by_cases hi' : Integrable (fun s => ‖f (x * a s)‖) ν
      · exact (convexOn_rpow hp).map_integral_le
          (Real.continuous_rpow_const hp'.le).continuousOn isClosed_Ici
          (Eventually.of_forall fun _ => norm_nonneg _) hi' hx
      · rw [integral_undef hi', Real.zero_rpow hp'.ne']
        exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    _ = _ := by
      rw [integral_const_mul, integral_integral_swap hF]
      have he (s : S) : (∫ x, F x s ∂μ) = ∫ x, ‖f x‖ ^ p ∂μ :=
        integral_mul_right_eq_self (fun x => ‖f x‖ ^ p) (a s)
      simp [he]

private theorem taylor_bound (u v w : ℝ → ℂ) (hu : ∀ s, HasDerivAt u (v s) s)
    (hv : ∀ s, HasDerivAt v (w s) s) (hw : Continuous w) (t : ℝ) :
    ‖u t - (u 0 + t • v 0)‖ ≤ t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, ‖w (s * t)‖ := by
  let U (s : ℝ) := u (s * t) + ((1 - s) * t) • v (s * t)
  let W (s : ℝ) := ((1 - s) * t ^ 2) • w (s * t)
  have hd (s : ℝ) : HasDerivAt U (W s) s := by
    have ht : HasDerivAt (fun r : ℝ => r * t) t s := by
      simpa using (hasDerivAt_id' s).mul_const t
    have hc : HasDerivAt (fun r : ℝ => (1 - r) * t) (-t) s := by
      simpa using ((hasDerivAt_id' s).const_sub 1).mul_const t
    have H := ((hu (s*t)).scomp s ht).add (hc.smul ((hv (s*t)).scomp s ht))
    convert H using 1
    · rfl
    · simp [W]; ring
  have hw' : Continuous W := by unfold W; fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hw'.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at H
  simp only [U, one_mul, sub_self, zero_mul, zero_smul, add_zero, sub_zero] at H
  rw [← H, ← integral_const_mul]
  refine (norm_integral_le_integral_norm W).trans ?_
  apply integral_mono_ae (hw'.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((show Continuous (fun s : ℝ => t ^ 2 * ‖w (s * t)‖) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  dsimp only [W]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg t))]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg t) (sub_le_self _ hs.1.le))
    (norm_nonneg _)

/-- Pointwise differentiation along the right translates by a curve. -/
def HasRightDerivative {H : Type*} [Group H] (a : ℝ → H) (u v : H → ℂ) : Prop :=
  ∀ x t, HasDerivAt (fun s => u (x * a s)) (v (x * a t)) t

/-- A quadratic error bound for the linearization of a curve of right translates.
Only pointwise derivatives along the curve are required. -/
theorem lpNorm_add_smul_le_of_rightDeriv (a : ℝ → G) (ha : Measurable a) (ha0 : a 0 = 1)
    {z : G → ℂ} (hd : HasRightDerivative a f h)
    (hd' : HasRightDerivative a h z)
    (hc : ∀ x, Continuous (fun s => z (x * a s))) (hm : Measurable z)
    (hp : 1 ≤ p) (hf : MemLp f (.ofReal p) μ) (hh : MemLp h (.ofReal p) μ)
    (hz : MemLp z (.ofReal p) μ) (t : ℝ) :
    lpNorm (f + t • h) (.ofReal p) μ ≤ lpNorm f (.ofReal p) μ + t ^ 2 * lpNorm z (.ofReal p) μ := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hft : MemLp (fun x => f (x * a t)) (.ofReal p) μ :=
    hf.comp_measurePreserving (measurePreserving_mul_right μ (a t))
  have hb := lpNorm_le_of_rightAverage ν (fun s => a (s*t))
    (ha.comp (measurable_id.mul_const t)) hp hm hz (hft.sub (hf.add (hh.const_smul t)))
    (sq_nonneg t) (fun x => by
      simpa only [ha0, mul_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] using
        taylor_bound _ _ _ (hd x) (hd' x) (hc x) t)
  have hp' : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  refine (lpNorm_le_lpNorm_add_lpNorm_sub hft hp').trans ?_
  rw [lpNorm_mul_right hf]
  exact add_le_add le_rfl hb

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T : V →ₗ[ℂ] (G → ℂ)} {v : V}

omit [SFinite μ] in
theorem LpLimitNorm.eq_of_rightTranslate (N : LpLimitNorm T μ v)
    (x y : V) (b : G) (he : ∀ g, T y g = T x (g * b))
    (hm : ∀ p, 2 < p → MemLp (T x) (.ofReal p) μ) : N.norm.norm y = N.norm.norm x := by
  refine tendsto_nhds_unique (N.tendsto y) ((N.tendsto x).congr' ?_)
  filter_upwards [eventually_two_lt] with p hp
  rw [show T y = fun g => T x (g * b) from funext he, lpNorm_mul_right (hm p hp)]

theorem LpLimitNorm.add_smul_le_of_rightDeriv (N : LpLimitNorm T μ v)
    (hmem : ∀ x p, 2 < p → MemLp (T x) (.ofReal p) μ)
    (x y z : V) (a : ℝ → G) (ha : Measurable a) (ha0 : a 0 = 1)
    (hd : HasRightDerivative a (T x) (T y))
    (hd' : HasRightDerivative a (T y) (T z))
    (hc : ∀ g, Continuous (fun s => T z (g * a s))) (hm : Measurable (T z)) (t : ℝ) :
    N.norm.norm (x + (t : ℂ) • y) ≤ N.norm.norm x + t ^ 2 * N.norm.norm z := by
  apply le_of_tendsto_of_tendsto (N.tendsto _) ((N.tendsto x).add ((N.tendsto z).const_mul (t^2)))
  filter_upwards [eventually_two_lt] with p hp
  have he : (t : ℂ) • T y = t • T y := by ext g; simp
  rw [map_add, map_smul, he, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (lpNorm_add_smul_le_of_rightDeriv a ha ha0 hd hd' hc hm
    (by linarith : 1 ≤ p) (hmem x p hp) (hmem y p hp) (hmem z p hp) t) lpNorm_nonneg

end Langlands.Analysis
