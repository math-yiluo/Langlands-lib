import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Large real parameters in a zeta integral with weight at most one -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global.FunctionalEquationComparison

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- A finite adelic zeta factor with normalized absolute value at most one on the support of
its test converges, as the real parameter grows, to the integral on the locus of norm one.
One absolutely convergent real value supplies the dominating function. -/
theorem tendsto_zetaWeight_integral (b : X → ℂ) (w : X → ℝ)
    (hb : AEStronglyMeasurable b μ) (hw : Measurable w)
    (hwpos : ∀ x, 0 < w x) (hbound : ∀ x, b x ≠ 0 → w x ≤ 1) {s₀ : ℝ}
    (hint : Integrable (fun x => b x * (w x : ℂ) ^ (s₀ : ℂ)) μ) :
    Tendsto (fun s : ℝ => ∫ x, b x * (w x : ℂ) ^ (s : ℂ) ∂μ) atTop
      (𝓝 (∫ x in {x | w x = 1}, b x ∂μ)) := by
  have hlevel : MeasurableSet {x | w x = 1} := hw (measurableSet_singleton 1)
  let F (s : ℝ) (x : X) := b x * ((w x ^ s : ℝ) : ℂ)
  have hF (s : ℝ) : F s = fun x => b x * (w x : ℂ) ^ (s : ℂ) :=
    funext fun x => congrArg (b x * ·) (Complex.ofReal_cpow (hwpos x).le s)
  have h₀ : Integrable (F s₀) μ := by rw [hF]; exact hint
  have hl : Tendsto (fun s : ℝ => ∫ x, F s x ∂μ) atTop
      (𝓝 (∫ x, {x | w x = 1}.indicator b x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F s₀ x‖) ?_ ?_ h₀.norm ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact hb.mul (Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_rpow_const hs).measurable.comp hw)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop s₀] with s hs
      apply Eventually.of_forall
      intro x
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (hwpos x).le _)]
      by_cases h : b x = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (hwpos x) (hbound x h) hs) (norm_nonneg _)
    · apply Eventually.of_forall
      intro x
      by_cases hx : w x = 1
      · rw [indicator_of_mem (show x ∈ {x | w x = 1} from hx)]
        simpa only [F, hx, Real.one_rpow, Complex.ofReal_one, mul_one] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => b x) atTop (𝓝 (b x)))
      rw [indicator_of_notMem (show x ∉ {x | w x = 1} from hx)]
      by_cases h : b x = 0
      · simpa only [F, h, zero_mul] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))
      have hwlt := lt_of_le_of_ne (hbound x h) hx
      have ht := tendsto_rpow_atTop_of_base_lt_one (w x) (by linarith [hwpos x]) hwlt
      simpa only [F, Function.comp_apply, Complex.ofReal_zero, mul_zero] using
        ((Complex.continuous_ofReal.tendsto 0).comp ht).const_mul (b x)
  simpa only [hF, integral_indicator hlevel] using hl

/-- If the coefficient is normalized to one on the norm-one part of the test support and
that part has finite, positive measure, the finite adelic factor is eventually nonzero. -/
theorem eventually_zetaWeight_integral_ne_zero (b : X → ℂ) (w : X → ℝ)
    (hb : AEStronglyMeasurable b μ) (hw : Measurable w)
    (hwpos : ∀ x, 0 < w x) (hbound : ∀ x, b x ≠ 0 → w x ≤ 1) {s₀ : ℝ}
    (hint : Integrable (fun x => b x * (w x : ℂ) ^ (s₀ : ℂ)) μ)
    (K : Set X) (hK : MeasurableSet K) (hKpos : 0 < μ K) (hKfin : μ K ≠ ⊤)
    (hunit : {x | w x = 1}.indicator b = K.indicator (fun _ => 1)) :
    ∀ᶠ s : ℝ in atTop, (∫ x, b x * (w x : ℂ) ^ (s : ℂ) ∂μ) ≠ 0 := by
  have hl := tendsto_zetaWeight_integral μ b w hb hw hwpos hbound hint
  have hlevel : MeasurableSet {x | w x = 1} := hw (measurableSet_singleton 1)
  have he : (∫ x in {x | w x = 1}, b x ∂μ) = (μ.real K : ℂ) := by
    rw [← integral_indicator hlevel, hunit, integral_indicator_const _ hK,
      Complex.real_smul, mul_one]
  rw [he] at hl
  have hp : (0 : ℝ) < μ.real K := ENNReal.toReal_pos hKpos.ne' hKfin
  exact hl.eventually (eventually_ne_nhds (Complex.ofReal_ne_zero.mpr hp.ne'))

end Langlands.Global.FunctionalEquationComparison
