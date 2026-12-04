import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Atoms of spectral integrals from their Cauchy transforms -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The Cauchy transform of the pushforward of an integrable density by a
real spectral parameter. -/
def realSpectralCauchyIntegral (μ : Measure X) (a : X → ℝ) (g : X → ℂ) (z : ℂ) : ℂ :=
  ∫ x, (z - (a x : ℂ))⁻¹ * g x ∂μ

private theorem norm_verticalCauchyKernel_le_one (b r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖(ε : ℂ) * Complex.I / ((b : ℂ) + (ε : ℂ) * Complex.I - (r : ℂ))‖ ≤ 1 := by
  have him : ((b : ℂ) + (ε : ℂ) * Complex.I - (r : ℂ)).im = ε := by
    simp [Complex.mul_im]
  have hnorm : ε ≤ ‖(b : ℂ) + (ε : ℂ) * Complex.I - (r : ℂ)‖ := by
    simpa only [him, abs_of_pos hε] using
      Complex.abs_im_le_norm ((b : ℂ) + (ε : ℂ) * Complex.I - (r : ℂ))
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hε]
  exact (div_le_iff₀ (hε.trans_le hnorm)).2 (by simpa only [one_mul] using hnorm)

/-- Multiplication by the imaginary displacement and approach from above
extract precisely the integral over the spectral fibre. -/
theorem tendsto_mul_realSpectralCauchyIntegral {μ : Measure X} {a : X → ℝ} {g : X → ℂ}
    (ha : Measurable a) (hg : Integrable g μ) (b : ℝ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * Complex.I *
      realSpectralCauchyIntegral μ a g ((b : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ x in a ⁻¹' {b}, g x ∂μ)) := by
  simp_rw [realSpectralCauchyIntegral, ← integral_const_mul, ← mul_assoc, ← div_eq_mul_inv]
  rw [← integral_indicator (ha (measurableSet_singleton b))]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖) ?_ ?_ hg.norm ?_
  · refine Eventually.of_forall fun ε => ?_
    exact (measurable_const.div (measurable_const.sub
      (Complex.measurable_ofReal.comp ha))).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_verticalCauchyKernel_le_one b (a x) hε)
  · refine Eventually.of_forall fun x => ?_
    by_cases h : a x = b
    · rw [indicator_of_mem (show x ∈ a ⁻¹' {b} from h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
      have hε₀ : (ε : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hε)) Complex.I_ne_zero
      rw [h, add_sub_cancel_left, div_self hε₀, one_mul]
    · rw [indicator_of_notMem (show x ∉ a ⁻¹' {b} from h)]
      have hden : (b : ℂ) - (a x : ℂ) ≠ 0 := by
        exact sub_ne_zero.mpr (fun he => h (Complex.ofReal_injective he.symm))
      have hnum : Continuous fun ε : ℝ => (ε : ℂ) * Complex.I :=
        Complex.continuous_ofReal.mul continuous_const
      have hdenfun : Continuous fun ε : ℝ => (b : ℂ) + (ε : ℂ) * Complex.I - (a x : ℂ) :=
        (continuous_const.add hnum).sub continuous_const
      have hcont : ContinuousAt (fun ε : ℝ =>
          ((ε : ℂ) * Complex.I / ((b : ℂ) + (ε : ℂ) * Complex.I - (a x : ℂ))) * g x) 0 :=
        (hnum.continuousAt.div hdenfun.continuousAt (by simpa using hden)).mul continuousAt_const
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- A difference of Cauchy transforms which extends continuously from above
at a real point has equal fibre integrals there. -/
theorem integral_fibre_eq_of_continuous_cauchy_difference {μ : Measure X} {ν : Measure Y}
    {a : X → ℝ} {c : Y → ℝ} {g : X → ℂ} {h : Y → ℂ}
    (ha : Measurable a) (hc : Measurable c) (hg : Integrable g μ) (hh : Integrable h ν)
    {b : ℝ} {F : ℂ → ℂ} (hF : ContinuousAt F (b : ℂ))
    (heq : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi 0] 0,
      realSpectralCauchyIntegral μ a g ((b : ℂ) + (ε : ℂ) * Complex.I) -
        realSpectralCauchyIntegral ν c h ((b : ℂ) + (ε : ℂ) * Complex.I) =
        F ((b : ℂ) + (ε : ℂ) * Complex.I)) :
    (∫ x in a ⁻¹' {b}, g x ∂μ) = ∫ y in c ⁻¹' {b}, h y ∂ν := by
  have hnum : Continuous fun ε : ℝ => (ε : ℂ) * Complex.I :=
    Complex.continuous_ofReal.mul continuous_const
  have hnum₀ : Tendsto (fun ε : ℝ => (ε : ℂ) * Complex.I) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa using hnum.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  have hline : Tendsto (fun ε : ℝ => (b : ℂ) + (ε : ℂ) * Complex.I)
      (𝓝[Set.Ioi 0] 0) (𝓝 (b : ℂ)) := by
    simpa using tendsto_const_nhds.add hnum₀
  have hzero : Tendsto (fun ε : ℝ => (ε : ℂ) * Complex.I *
      F ((b : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have h0 := hnum₀.mul (hF.tendsto.comp hline)
    rw [zero_mul] at h0
    exact h0
  have hlim := (tendsto_mul_realSpectralCauchyIntegral ha hg b).sub
    (tendsto_mul_realSpectralCauchyIntegral hc hh b)
  have hlim' := hlim.congr' (f₂ := fun ε : ℝ =>
    (ε : ℂ) * Complex.I * F ((b : ℂ) + (ε : ℂ) * Complex.I)) (by
      filter_upwards [heq] with ε hε
      rw [← mul_sub, hε])
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim' hzero)

/-- The quadratic resolvent parameter on a nonzero real normed vector
space has Haar-null fibres. -/
theorem measure_quadratic_spectralFibre_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    (c b : ℝ) : μ ((fun x : E => c - ‖x‖ ^ 2) ⁻¹' {b}) = 0 := by
  refine measure_mono_null (t := Metric.sphere (0 : E) (Real.sqrt (c - b))) ?_
    (addHaar_sphere μ 0 _)
  intro x hx
  change c - ‖x‖ ^ 2 = b at hx
  change dist x 0 = Real.sqrt (c - b)
  rw [dist_zero_right, show c - b = ‖x‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg x)]

/-- Every integrable density on a positive-dimensional real slice has zero
atom for the quadratic resolvent parameter there. -/
theorem tendsto_mul_realSpectralCauchyIntegral_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {g : E → ℂ} (hg : Integrable g μ) (c b : ℝ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * Complex.I *
      realSpectralCauchyIntegral μ (fun x : E => c - ‖x‖ ^ 2) g
        ((b : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have h := tendsto_mul_realSpectralCauchyIntegral (a := fun x : E => c - ‖x‖ ^ 2)
    (continuous_const.sub (continuous_norm.pow 2)).measurable hg b
  rw [setIntegral_measure_zero g (measure_quadratic_spectralFibre_eq_zero μ c b)] at h
  exact h

end Langlands.Analysis
