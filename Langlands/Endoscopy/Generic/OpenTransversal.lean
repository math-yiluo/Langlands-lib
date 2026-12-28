import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Constructions

/-! # Open transversals for classes enumerated by continuous maps -/

namespace Langlands.Endoscopy.Generic
open TopologicalSpace
universe u

/-- On a finite disjoint union of locally compact totally disconnected spaces, a finite continuous
enumeration without repetitions on an invariant open set gives an open
fundamental domain. -/
def OpenTransversalStatement : Prop :=
  ∀ {n : ℕ} (X : Fin n → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, LocallyCompactSpace (X i)]
    [∀ i, TotallyDisconnectedSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    (S : Set (Sigma X)) (R : Sigma X → Sigma X → Prop),
    IsOpen S → Equivalence R → (∀ x ∈ S, ∀ y, R x y → y ∈ S) →
    (∀ i, ∃ (m : ℕ) (f : Fin m → X i → Sigma X), (∀ j, Continuous (f j)) ∧
      ∀ x, Sigma.mk i x ∈ S →
        Function.Injective (fun j => f j x) ∧ ∀ y, R ⟨i,x⟩ y ↔ ∃ j, f j x = y) →
    ∃ U ⊆ S, IsOpen U ∧ ∀ x ∈ S, ∃! y, y ∈ U ∧ R x y

end Langlands.Endoscopy.Generic
