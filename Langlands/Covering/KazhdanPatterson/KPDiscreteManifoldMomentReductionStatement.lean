import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteMomentStatement
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors
import Langlands.Analysis.OperatorTraceIsometry

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped InnerProductSpace ContDiff Manifold

/-- Signed moments with traces of positive operators on a real Lie group give
squared-norm comparison data. -/
def KPDiscreteManifoldMomentReductionStatement : Prop :=
  ∀ (W I L F : Type) (p : F → I ⊕ L → ℂ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace M G] [LieGroup J ∞ G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    (H : I ⊕ L → Type) [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    [∀ k, CompleteSpace (H k)] (σ : ∀ k, G →* (H k →L[ℂ] H k))
    (hc : ∀ k, IsContinuousRepresentation (σ k)),
    (∀ k g x y, ⟪σ k g x, σ k g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ k, IsTopologicallyIrreducible (σ k)) →
    let A := fun k => integratedManifoldTestAction J (σ k) (hc k) μ
    let B := fun k t => (A k t).adjoint.comp (A k t)
    (∀ k t, IsTraceClass (B k t)) →
    ∀ (d : I ⊕ L → ℝ) (z : L → ℂ), (∀ l, ‖z l‖ = 1) →
    (∀ (r : ℝ) (f : F) (t : ManifoldTestFunction J G),
      KPDiscreteHeckeMoment W (fun k : I ⊕ L =>
        if d k = r then Sum.elim (fun _ => (1 : ℂ)) (fun l => -z l) k * p f k *
          operatorTrace (B k t) else 0)) →
    KPDiscreteSquareComparison W I L F p

end Langlands.KazhdanPatterson
