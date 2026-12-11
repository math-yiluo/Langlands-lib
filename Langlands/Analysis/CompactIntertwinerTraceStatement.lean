import Langlands.Analysis.CompactGroupAverage
import Langlands.Analysis.OperatorTrace
import Mathlib.LinearAlgebra.Trace

/-! # The trace of a compact character-weighted average -/

open Matrix MeasureTheory Langlands.Analysis.OperatorIdeals

set_option autoImplicit false

namespace Langlands.Analysis

universe u v

/-- Averaging against the inverse matrix character, with operators on the two representations,
has trace equal to the induced trace on the space of intertwiners. -/
def CompactIntertwinerTraceStatement : Prop :=
  ∀ {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : K →* (H →L[ℂ] H)) (_hσ : Continuous fun p : K × H => σ p.1 p.2)
    {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) (_hτ : Continuous τ)
    [FiniteDimensional ℂ (intertwinersOf σ d τ)] (B : H →L[ℂ] H)
    (S : Matrix (Fin d) (Fin d) ℂ) (C : Module.End ℂ (intertwinersOf σ d τ)),
    (∀ (f : intertwinersOf σ d τ) (y : Fin d → ℂ),
      (C f).val y = B (f.val (S *ᵥ y))) →
    ∃ T : H →L[ℂ] H, IsTraceClass T ∧
      operatorTrace T = LinearMap.trace ℂ (intertwinersOf σ d τ) C ∧
      ∀ x : H, Integrable (fun k : K => Matrix.trace (τ k⁻¹ * S) • σ k (B x)) μ ∧
        T x = ∫ k : K, Matrix.trace (τ k⁻¹ * S) • σ k (B x) ∂μ

end Langlands.Analysis
