import Langlands.Global.KernelLimitExtension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Extending kernel limits across a negligible exceptional set -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {Z ι : Type*} [MeasurableSpace Z] {l : Filter ι}

/-- The weighted differences admit integrable upper bounds whose integrals
converge for each cutoff, with limiting bounds tending to zero. -/
def HasVanishingKernelError (μ : Measure Z) (l : Filter ι) (w : ι → Z → ℂ)
    (f : Z → ℂ) (u : ℕ → Z → ℂ) : Prop :=
  ∃ A : ℕ → ι → Z → ℝ, (∀ n i, Integrable (A n i) μ) ∧
    (∀ n i z, ‖(f z - u n z) * w i z‖ ≤ A n i z) ∧
    ∃ M : ℕ → ℝ, Tendsto M atTop (𝓝 0) ∧
      ∀ n, Tendsto (fun i => ∫ z, A n i z ∂μ) l (𝓝 (M n))

private theorem integrable_of_bounded_approximation {ξ : Measure Z} {f : Z → ℂ}
    {u : ℕ → Z → ℂ} (hf : AEStronglyMeasurable f ξ) (hi : ∀ n, Integrable (u n) ξ)
    (ht : ∀ᵐ z ∂ξ, Tendsto (fun n => u n z) atTop (𝓝 (f z)))
    {C : ℝ} (hb : ∀ n, (∫ z, ‖u n z‖ ∂ξ) ≤ C) : Integrable f ξ := by
  refine ⟨hf, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have he : (∫⁻ z, ‖f z‖ₑ ∂ξ) = ∫⁻ z, liminf (fun n => ‖u n z‖ₑ) atTop ∂ξ := by
    apply lintegral_congr_ae
    filter_upwards [ht] with z hz using hz.enorm.liminf_eq.symm
  rw [he]
  refine lt_of_le_of_lt (lintegral_liminf_le' (fun n => (hi n).aestronglyMeasurable.enorm)) ?_
  refine lt_of_le_of_lt ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans (limsup_le_of_le (by isBoundedDefault) ?_))
    (ENNReal.ofReal_lt_top (r := C))
  exact Eventually.of_forall fun n => by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    exact ENNReal.ofReal_le_ofReal (hb n)

/-- Suppose the limit holds for the cutoff tests and their absolute values.
The zeroth cutoff is zero, so its error bound controls the entire test. -/
theorem HasVanishingKernelError.extend [l.NeBot] {μ ξ : Measure Z} {w : ι → Z → ℂ}
    {f : Z → ℂ} {u : ℕ → Z → ℂ} (he : HasVanishingKernelError μ l w f u)
    (m : ℂ) (hf : AEStronglyMeasurable f ξ) (h0 : ∀ z, u 0 z = 0)
    (hb : ∀ n z, ‖u n z‖ ≤ ‖f z‖) (ht : ∀ᵐ z ∂ξ, Tendsto (fun n => u n z) atTop (𝓝 (f z)))
    (hj : ∀ i, Integrable (fun z => f z * w i z) μ)
    (hi : ∀ n, Integrable (u n) ξ)
    (hu : ∀ n i, Integrable (fun z => u n z * w i z) μ)
    (hv : ∀ n, Tendsto (fun i => m * ∫ z, u n z * w i z ∂μ) l (𝓝 (∫ z, u n z ∂ξ)))
    (hn : ∀ n, Tendsto (fun i => m * ∫ z, (‖u n z‖ : ℂ) * w i z ∂μ) l
      (𝓝 (∫ z, (‖u n z‖ : ℂ) ∂ξ))) :
    Integrable f ξ ∧ Tendsto (fun i => m * ∫ z, f z * w i z ∂μ) l (𝓝 (∫ z, f z ∂ξ)) := by
  obtain ⟨A, hA, hdom, M, hM, hlim⟩ := he
  have hfi : Integrable f ξ := by
    refine integrable_of_bounded_approximation hf hi ht (C := ‖m‖ * M 0) (fun n => ?_)
    have h := (hn n).norm
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg (fun _ => norm_nonneg _))] at h
    apply le_of_tendsto_of_tendsto' h ((hlim 0).const_mul ‖m‖)
    intro i
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply norm_integral_le_of_norm_le (hA 0 i)
    exact ae_of_all _ fun z => by
      have hd := hdom 0 i z
      rw [h0, sub_zero, norm_mul] at hd
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (hb n z) (norm_nonneg _)).trans hd
  refine ⟨hfi, Metric.tendsto_nhds.mpr ?_⟩
  have hconv := tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun n => (hi n).aestronglyMeasurable) hfi.norm (fun n => ae_of_all _ (hb n)) ht
  intro ε hε
  have hsmall : Tendsto (fun n => ‖m‖ * M n + dist (∫ z, u n z ∂ξ) (∫ z, f z ∂ξ)) atTop (𝓝 0) := by
    simpa using (hM.const_mul ‖m‖).add (hconv.dist (tendsto_const_nhds (x := ∫ z, f z ∂ξ)))
  obtain ⟨n, hn'⟩ := (hsmall.eventually (gt_mem_nhds hε)).exists
  have h := ((hlim n).const_mul ‖m‖).add ((hv n).dist (tendsto_const_nhds (x := ∫ z, f z ∂ξ)))
  filter_upwards [h.eventually (gt_mem_nhds hn')] with i hi'
  refine lt_of_le_of_lt (dist_triangle _ (m * ∫ z, u n z * w i z ∂μ) _) ?_
  refine lt_of_le_of_lt (add_le_add_left ?_ _) hi'
  rw [dist_eq_norm, ← mul_sub, norm_mul, ← integral_sub (hj i) (hu n i)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le (hA n i)
  exact ae_of_all _ fun z => by rw [← sub_mul]; exact hdom n i z

end Langlands.Global.WeilSiegel
