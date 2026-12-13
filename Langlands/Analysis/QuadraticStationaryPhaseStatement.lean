import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Quadratic stationary phase for smooth compactly supported amplitudes -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open MeasureTheory Filter
open scoped ContDiff Topology

universe u

/-- The leading term for a nondegenerate real quadratic phase after dilation of
its amplitude. The constant may depend on the form and Haar measure. -/
def QuadraticStationaryPhaseStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm ℝ E), B.IsSymm → B.Nondegenerate →
  ∃ c : ℂ, c ≠ 0 ∧
  ∀ a : E → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
    Tendsto (fun s : ℝ => ∫ x, Complex.exp (Complex.I * (B x x : ℂ)) * a (s • x) ∂μ)
      (𝓝[>] 0) (𝓝 (c * a 0))

end Langlands.Analysis
