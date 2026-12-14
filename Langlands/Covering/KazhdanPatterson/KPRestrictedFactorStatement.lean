import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.UnitaryOccurrence Langlands.Analysis Filter Topology
open scoped InnerProductSpace RestrictedProduct

/-- An irreducible factor of the commuting action, with scalar compression of
translations and with prescribed level at almost every place. -/
def KPRestrictedFactorStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (K : ∀ i, Subgroup (G i)) (H : Type) [Group H]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    (π : (Πʳ i, [G i, K i]) →* (E →L[ℂ] E)) (σ : H →* (E →L[ℂ] E)),
    (∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) → (∀ x, Continuous fun g => π g x) →
    (∀ g x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ h b, Commute (σ h) (π b)) →
    (∀ Q : Submodule ℂ E, IsClosed (Q : Set E) → (∀ b, ∀ x ∈ Q, π b x ∈ Q) →
      (∀ h, ∀ x ∈ Q, σ h x ∈ Q) → Q = ⊥ ∨ Q = ⊤) →
    let A := fun i => heckeAlgebra (π.comp (RestrictedProduct.mulSingleMonoidHom K i))
    (∀ i, ∀ U ∈ 𝓝 (1 : G i), ∃ L : Subgroup (G i), (L : Set (G i)) ⊆ U ∧
      FiniteDimensional ℂ (A i L)) →
    (∀ᶠ i in cofinite, FiniteDimensional ℂ (A i (K i)) ∧ ∀ a ∈ A i (K i), ∃ c : ℂ, a = c • 1) →
    ∃ W : Submodule ℂ E, IsIrreducibleInvariantSubspace σ W ∧
      (∀ b, ∃ c : ℂ, ∀ x ∈ W, ∀ y ∈ W, ⟪y, π b x⟫_ℂ = c * ⟪y, x⟫_ℂ) ∧
      ∃ S : Finset ι, ∀ b : Πʳ i, [G i, K i], (∀ i, b i ∈ K i) → (∀ i ∈ S, b i = 1) →
        ∀ x ∈ W, π b x = x

end Langlands.KazhdanPatterson
