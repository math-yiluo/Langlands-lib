import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors
import Langlands.Analysis.OperatorTraceIsometry

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped InnerProductSpace ContDiff Manifold

/-- Positive integrated tests commute with equivariant operators and restrict
to the corresponding positive tests on an irreducible occurrence. Trace class
can be checked after a separating family of equivariant tests. -/
def KPPositiveOccurrenceTraceStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type) [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
    (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace M G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (σ : G →* (V →L[ℂ] V)) (τ : G →* (W →L[ℂ] W))
    (hσ : IsContinuousRepresentation σ) (hτ : IsContinuousRepresentation τ),
    (∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ g x y, ⟪τ g x, τ g y⟫_ℂ = ⟪x, y⟫_ℂ) → IsTopologicallyIrreducible τ →
    ∀ j : W →L[ℂ] V, j ≠ 0 → (∀ g w, j (τ g w) = σ g (j w)) →
    ∀ t : ManifoldTestFunction J G,
    let A := integratedManifoldTestAction J σ hσ μ t
    let B := integratedManifoldTestAction J τ hτ μ t
    let X := A.adjoint ∘L A
    let Y := B.adjoint ∘L B
    (∀ D : V →L[ℂ] V, (∀ g, Commute D (σ g)) → Commute X D) ∧
      X ∘L j = j ∘L Y ∧
      ((∀ x : V, x ≠ 0 → ∃ D : V →L[ℂ] V, (∀ g, Commute D (σ g)) ∧ D x ≠ 0 ∧
        IsTraceClass (D ∘L X)) → IsTraceClass Y)

end Langlands.KazhdanPatterson
