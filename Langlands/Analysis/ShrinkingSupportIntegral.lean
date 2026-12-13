import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integrals against weights with shrinking support -/

open Filter Function MeasureTheory Set Topology

namespace Langlands.Analysis

/-- Nonnegative weights with unit mass and shrinking compact support average a locally
continuous function to its value at the point of concentration. -/
theorem tendsto_integral_smul_of_shrinking_support
    {X E ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {l : Filter ι} {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U)
    {f : X → E} (hf : ContinuousOn f U) {w : ι → X → ℝ}
    (hw : ∀ i, Continuous (w i)) (hwc : ∀ i, HasCompactSupport (w i))
    (hw0 : ∀ i y, 0 ≤ w i y) (hw1 : ∀ i, ∫ y, w i y ∂μ = 1)
    (hs : ∀ V ∈ 𝓝 x, ∀ᶠ i in l, tsupport (w i) ⊆ V) :
    Tendsto (fun i => ∫ y, w i y • f y ∂μ) l (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hUx := hU.mem_nhds hx
  have hV : {y | dist (f y) (f x) < ε / 2} ∈ 𝓝 x :=
    (hf.continuousAt hUx).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hs U hUx, hs _ hV] with i hiU hiV
  have hwI := (hw i).integrable_of_hasCompactSupport (hwc i) (μ := μ)
  have hfC : Continuous (fun y => w i y • f y) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ U
    · exact (hw i).continuousAt.smul (hf.continuousAt (hU.mem_nhds hy))
    · have hnot : y ∈ (tsupport (w i))ᶜ := fun h => hy (hiU h)
      refine (continuousAt_const (y := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hfI : Integrable (fun y => w i y • f y) μ :=
    hfC.integrable_of_hasCompactSupport (hwc i).smul_right
  have hsub : (∫ y, w i y • f y ∂μ) - f x = ∫ y, w i y • (f y - f x) ∂μ := by
    simp_rw [smul_sub]
    rw [integral_sub hfI (hwI.smul_const (f x)), integral_smul_const, hw1 i, one_smul]
  rw [dist_eq_norm, hsub]
  calc
    ‖∫ y, w i y • (f y - f x) ∂μ‖ ≤ ∫ y, w i y * (ε / 2) ∂μ := by
      refine norm_integral_le_of_norm_le (hwI.mul_const _) (ae_of_all _ fun y => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hw0 i y)]
      by_cases hy : w i y = 0
      · simp [hy]
      · have hy' := hiV (subset_tsupport _ hy)
        change dist (f y) (f x) < ε / 2 at hy'
        rw [dist_eq_norm] at hy'
        exact mul_le_mul_of_nonneg_left hy'.le (hw0 i y)
    _ = ε / 2 := by rw [integral_mul_const, hw1 i, one_mul]
    _ < ε := half_lt_self hε

end Langlands.Analysis
