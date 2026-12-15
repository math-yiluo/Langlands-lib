import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic

noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace Langlands.Analysis

/-- Continuous L² functions detecting all radial directions up to bounded
errors on a compact parameter space give a common continuous majorant. -/
def RadialMajorantStatement : Prop :=
  ∀ (Q : Type) [TopologicalSpace Q] [MeasurableSpace Q] (ν : Measure Q) [IsFiniteMeasure ν]
    (K : Type) [TopologicalSpace K] [CompactSpace K]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (t : Q → K) (w : Q → E),
    (∀ k : K, ∀ v : E, v ≠ 0 → ∃ s : K → E →L[ℂ] ℂ, Continuous s ∧ s k v ≠ 0 ∧
      ∃ (f : Q → ℂ) (b : ℝ), Continuous f ∧ MemLp f 2 ν ∧
        ∀ x, ‖s (t x) (w x)‖ ≤ b + ‖f x‖) →
    ∃ g : Q → ℝ, Continuous g ∧ Integrable (fun x => g x ^ 2) ν ∧
      ∀ x, 1 + ‖w x‖ ≤ g x

end Langlands.Analysis
