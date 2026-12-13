import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.UnitaryOccurrence Langlands.Analysis
open scoped InnerProductSpace

/-- Extract an irreducible factor at a fixed level for the commuting action,
with scalar compression of every translation of the level group. -/
def KPDiscreteFixedSpaceOccurrenceStatement : Prop :=
  ∀ (B H E : Type) [Group B] [Group H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : B →* (E →L[ℂ] E)) (σ : H →* (E →L[ℂ] E)),
    (∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ h b, Commute (σ h) (π b)) →
    (∀ Q : Submodule ℂ E, IsClosed (Q : Set E) → (∀ b, ∀ x ∈ Q, π b x ∈ Q) →
      (∀ h, ∀ x ∈ Q, σ h x ∈ Q) → Q = ⊥ ∨ Q = ⊤) →
    ∀ K : Subgroup B, fixedSpace π K ≠ ⊥ → FiniteDimensional ℂ (heckeAlgebra π K) →
    ∃ W : Submodule ℂ E, W ≤ fixedSpace π K ∧ IsIrreducibleInvariantSubspace σ W ∧
      ∀ b, ∃ c : ℂ, ∀ x ∈ W, ∀ y ∈ W, ⟪y, π b x⟫_ℂ = c * ⟪y, x⟫_ℂ

end Langlands.KazhdanPatterson
