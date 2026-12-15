import Langlands.Covering.KazhdanPatterson.KPFiniteLevelKernel
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis
open scoped InnerProductSpace ContDiff Manifold

/-- An integrable bound on squared evaluation norms at joint levels suffices
for trace class of a product with a positive manifold test. -/
def KPJointLevelEvaluationStatement : Prop :=
  ∀ (G : Type) [Group G] (S : Type) (D : S → Type) [∀ v, Group (D v)]
    [∀ v, TopologicalSpace (D v)] [∀ v, IsTopologicalGroup (D v)]
    [∀ v, SecondCountableTopology (D v)] [∀ v, MeasurableSpace (D v)] [∀ v, BorelSpace (D v)]
    [∀ v, T2Space (D v)] [∀ v, LocallyCompactSpace (D v)] [∀ v, TotallyDisconnectedSpace (D v)]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* (E →L[ℂ] E)) (ι : ∀ v, D v →* G) (U : Subgroup G)
    (μ : ∀ v, Measure (D v)) [∀ v, (μ v).IsHaarMeasure]
    (hn : ∀ b x, ‖π b x‖ = ‖x‖) (hc : ∀ v x, Continuous fun b => π (ι v b) x),
    (∀ a ∈ U, ∀ v b, Commute (π a) (π (ι v b))) →
    (∀ v w, v ≠ w → ∀ a b, Commute (π (ι v a)) (π (ι w b))) →
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : Type) [TopologicalSpace M] (J : ModelWithCorners ℝ F M)
    (H : Type) [Group H] [TopologicalSpace H] [ChartedSpace M H] [MeasurableSpace H] [BorelSpace H]
    (m : Measure H) [IsFiniteMeasureOnCompacts m]
    (σ : H →* (E →L[ℂ] E)) (hσ : IsContinuousRepresentation σ),
    (∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) → (∀ g b, Commute (σ g) (π b)) →
  ∀ (t : ManifoldTestFunction J H) (X : Type) [MeasurableSpace X] (ν : Measure X)
    (j : E →L[ℂ] Lp ℂ 2 ν), j.adjoint ∘L j = 1 →
    let A := integratedManifoldTestAction J σ hσ m t
    (∀ V : ∀ v, OpenSubgroup (D v), (∀ v, IsCompact (V v : Set (D v))) →
      let W := kpJointLevel ι U (fun v => (V v).toSubgroup)
      ∃ (k : X → E →L[ℂ] ℂ) (g : X → ℝ), Integrable g ν ∧
        (∀ z ∈ fixedSpace π W, (j (A z) : X → ℂ) =ᵐ[ν] fun x => k x z) ∧
        (∀ᵐ x ∂ν, ‖k x‖ ^ 2 ≤ g x)) →
    ∀ (f : ∀ v, SchwartzBruhat (D v)) (l : List S), (∀ v, v ∈ l) →
      IsTraceClass (kpFiniteTests π ι μ hn hc f l ∘L
        ((A.adjoint ∘L A) ∘L (fixedSpace π U).starProjection))

end Langlands.KazhdanPatterson
