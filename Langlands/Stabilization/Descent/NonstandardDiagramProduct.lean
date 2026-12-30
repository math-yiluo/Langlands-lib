import Langlands.Stabilization.Descent.NonstandardBound

/-! # The nonstandard induction integer on diagram factors -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard

variable {F : Type} [Field F] {A B C D : Pinned F}

namespace Bound

def linked (i j : Vertex B) : Prop := B.datum.datum.pairing i.val j.val ≠ 0

/-- Inclusion of a union of full components of the target diagram.
The positive scalar may depend on the component. -/
structure Factor (T : Triple A B) (U : Triple C D) where
  root : B.datum.I ↪ D.datum.I
  vertex : Vertex B ↪ Vertex D
  simple : ∀ i, (vertex i).val = root i.val
  action : ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (i : Vertex B),
    (D.pin.galoisAction σ).indexEquiv (root i.val) =
      root ((B.pin.galoisAction σ).indexEquiv i.val)
  edges : ∀ i j, linked (vertex i) (vertex j) ↔ linked i j
  closed : ∀ i j, linked (vertex i) j ∨ linked j (vertex i) → ∃ k, vertex k = j
  scale : ∀ i, ∃ q : ℚ, 0 < q ∧ ∀ j ∈ component i, U.b (vertex j).val = q * T.b j.val

end Bound

open Langlands.Stabilization.Descent.Nonstandard.Bound

/-- The induction integer is monotone on factors and takes the maximum
on two factors covering the diagram, allowing separate homotheties. -/
def NonstandardDiagramProductStatement : Prop :=
  ∀ (F : Type) [Field F] (A B C D : Pinned F) (T : Triple A B) (U : Triple C D)
    (e : Factor T U),
    (∀ i, e.vertex '' component i = component (e.vertex i) ∧ degree i = degree (e.vertex i) ∧
      cost (scales T i) = cost (scales U (e.vertex i))) ∧
    inductionBound T ≤ inductionBound U ∧
    ∀ (P Q : Pinned F) (S : Triple P Q) (f : Factor S U),
      (∀ i, i ∈ Set.range e.vertex ∨ i ∈ Set.range f.vertex) →
        inductionBound U = max (inductionBound T) (inductionBound S)

end Langlands.Stabilization.Descent.Nonstandard
