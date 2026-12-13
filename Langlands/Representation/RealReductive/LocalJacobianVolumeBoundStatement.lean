import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.Set.Card

open MeasureTheory Filter Set Topology
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- A local lower bound for coordinate Jacobians controls the weighted volume
when a common relation bounds the number of possible preimages. -/
def LocalJacobianVolumeBoundStatement
    (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (μ : Measure X) (ν : Measure E), ν.IsAddHaarMeasure →
  ∀ (w : X → ℝ≥0∞) (S : Set X) (B : Set E), MeasurableSet B →
  ∀ (r : E → Set X) (N : ℕ), (∀ y ∈ B, (r y).Finite ∧ (r y).ncard ≤ N) →
  ∀ (K C : ℝ), 0 < K → 0 < C →
    (∀ x ∈ S, ContinuousAt w x ∧
      ∃ (φ : E → X) (ψ : E → E), Continuous φ ∧ φ 0 = x ∧
        (∀ U ∈ 𝓝 (0 : E), φ '' U ∈ 𝓝 x) ∧
        (∃ V ∈ 𝓝 (0 : E), ∀ T ⊆ V, MeasurableSet T → μ (φ '' T) ≤ ENNReal.ofReal K * ν T) ∧
        (∀ᶠ t in 𝓝 (0 : E), ψ t ∈ B ∧ φ t ∈ r (ψ t)) ∧
        ContDiffAt ℝ 1 ψ 0 ∧ w x < ENNReal.ofReal C * ENNReal.ofReal |(fderiv ℝ ψ 0).det|) →
    μ.withDensity w S ≤ (ENNReal.ofReal C * ENNReal.ofReal K) * (N * ν B)

end Langlands.RealReductive
