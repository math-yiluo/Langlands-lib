import Langlands.Covering.KazhdanPatterson.KPDiscreteTraceSum

/-! # Projection onto a labelled part of a discrete expansion -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped Classical

/-- The closed sum of the summands carrying a given ordinary label. -/
def kpOrdinaryLabelSpace {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Set (Submodule ℂ E)) (d : Submodule ℂ E → ℝ) (a : ℝ) : Submodule ℂ E :=
  (sSup {P ∈ A | d P = a}).topologicalClosure

instance kpOrdinaryLabelSpace.completeSpace {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : Set (Submodule ℂ E))
    (d : Submodule ℂ E → ℝ) (a : ℝ) : CompleteSpace (kpOrdinaryLabelSpace A d a) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Insert an ordinary label projection on the right of a test, allowing
for a scalar in the finite operator. -/
def KPOrdinaryLabelProjectionStatement : Prop :=
  ∀ {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Group G]
    (π : Representation ℂ G E), (∀ g x, ‖π g x‖ = ‖x‖) →
  ∀ (A : Set (Submodule ℂ E)), (∀ P ∈ A, IsIrreducibleSubrepresentation π P) →
    A.Pairwise (fun P Q => P ⟂ Q) →
  ∀ (D : Submodule ℂ E) [CompleteSpace D], (sSup A).topologicalClosure = D →
  ∀ (d : Submodule ℂ E → ℝ) (a : ℝ),
    let M := (kpOrdinaryLabelSpace A d a).starProjection
    (∀ g x, M (π g x) = π g (M x)) ∧
    (∀ T : E →L[ℂ] E, IsTraceClass (D.orthogonalProjectionOnto ∘L T ∘L D.subtypeL) →
      IsTraceClass (D.orthogonalProjectionOnto ∘L (T ∘L M) ∘L D.subtypeL)) ∧
    ∀ (P : Submodule ℂ E), P ∈ A → ∀ (r : ℂ) (X B : E →L[ℂ] E),
      kpDiscreteTraceWeight A ((r • X) ∘L (B ∘L M)) P =
        if d P = a then r * kpDiscreteTraceWeight A (X ∘L B) P else 0

end Langlands.KazhdanPatterson
