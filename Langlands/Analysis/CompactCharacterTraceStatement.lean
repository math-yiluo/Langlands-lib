import Langlands.Analysis.CompactGroupAverage
import Langlands.Analysis.OperatorTrace

/-!
# The trace of a character integral on a compact group

Let `K` be a compact group with a left-invariant probability measure `dk`, `π` a continuous
representation of `K` on a Hilbert space `H`, and `τ` a continuous representation of `K` on
`ℂ^d`, given by matrices. If the space `Hom_K(τ, π)` of intertwiners (`intertwinersOf π d τ`)
is finite-dimensional, the operator `∫_K tr τ(k⁻¹) π(k) dk` is trace class with trace
`dim Hom_K(τ, π)`. This file states the result; see `CompactCharacterTraceStatement.md`.
-/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals

namespace Langlands.Analysis

universe uK uH

/-- **The trace of a character integral on a compact group.** Let `K` be a compact
topological group with Borel σ-algebra and a left-invariant probability measure `μ`, let `π`
be a representation of `K` on a complex Hilbert space `H` by bounded operators with
`(k, x) ↦ π(k) x` continuous, and let `τ : K →* Matrix (Fin d) (Fin d) ℂ` be a continuous
matrix representation whose space of intertwiners `intertwinersOf π d τ` (the linear maps
`T : ℂ^d → H` with `T(τ(k) y) = π(k) T(y)`) is finite-dimensional. Then for every `x ∈ H`
the function `k ↦ tr τ(k⁻¹) · π(k) x` is Bochner integrable, and the operator
`T x = ∫_K tr τ(k⁻¹) π(k) x dμ(k)` is a bounded trace-class operator whose trace is
`dim_ℂ (intertwinersOf π d τ)`. -/
def CompactCharacterTraceStatement : Prop :=
  ∀ (K : Type uK) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsMulLeftInvariant]
    [IsProbabilityMeasure μ]
    (H : Type uH) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : K →* (H →L[ℂ] H)), (Continuous fun p : K × H => π p.1 p.2) →
    ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      FiniteDimensional ℂ (intertwinersOf π d τ) →
      ∃ T : H →L[ℂ] H, IsTraceClass T ∧
        operatorTrace T = (Module.finrank ℂ (intertwinersOf π d τ) : ℂ) ∧
        ∀ x : H, Integrable (fun k : K => (τ k⁻¹).trace • π k x) μ ∧
          T x = ∫ k, (τ k⁻¹).trace • π k x ∂μ

end Langlands.Analysis
