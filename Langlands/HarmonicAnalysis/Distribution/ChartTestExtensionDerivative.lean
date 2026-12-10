import Langlands.HarmonicAnalysis.Distribution.SmoothChartVectorField

/-! # Derivative of a test function extended through a chart -/

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Distributions Matrix Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.HarmonicAnalysis

variable {E X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On the chart target, differentiation of an extended chart test is the chain rule. -/
theorem fderiv_chartTestToFullCLM (e : OpenPartialHomeomorph E X)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) (f : 𝓓(chartSource e, ℝ))
    {y : X} (hy : y ∈ e.target) :
    fderiv ℝ (chartTestToFullCLM e hei f) y =
      (fderiv ℝ f (e.symm y)).comp (fderiv ℝ e.symm y) := by
  have heq : (chartTestToFullCLM e hei f : X → ℝ) =ᶠ[𝓝 y] (f : E → ℝ) ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact chartTestToFullCLM_apply_of_mem e hei f hz
  have hdi := (hei.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hd := (f.contDiff.differentiable (by simp) (e.symm y)).hasFDerivAt
  exact ((hd.comp y hdi.hasFDerivAt).congr_of_eventuallyEq heq).fderiv

end Langlands.HarmonicAnalysis
