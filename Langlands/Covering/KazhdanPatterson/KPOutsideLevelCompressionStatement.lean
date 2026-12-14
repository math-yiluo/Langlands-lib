import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.UnitaryOccurrence
open scoped InnerProductSpace RestrictedProduct

/-- The level subgroup supported outside a set of places. -/
def kpOutsideLevel {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    (S : Set ι) : Subgroup (Πʳ i, [G i, K i]) where
  carrier := {g | (∀ i, g i ∈ K i) ∧ ∀ i ∈ S, g i = 1}
  one_mem' := ⟨fun i => (K i).one_mem, fun _ _ => rfl⟩
  mul_mem' {x y} hx hy := ⟨fun i => (K i).mul_mem (hx.1 i) (hy.1 i), fun i hi => by
    change x i * y i = 1
    rw [hx.2 i hi, hy.2 i hi, one_mul]⟩
  inv_mem' {x} hx := ⟨fun i => (K i).inv_mem (hx.1 i), fun i hi => by
    change (x i)⁻¹ = 1
    rw [hx.2 i hi, inv_one]⟩

/-- Project to the outside level. The local fixed spaces outside the selected
set must be nonzero, and the local translations there must compress to scalars. -/
def KPOutsideLevelCompressionStatement : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (G : ι → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    (H : Type) [Group H] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : (Πʳ i, [G i, K i]) →* (E →L[ℂ] E)) (σ : H →* (E →L[ℂ] E)),
    (∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ h x y, ⟪σ h x, σ h y⟫_ℂ = ⟪x, y⟫_ℂ) → (∀ h g, Commute (σ h) (π g)) →
    (∀ N : Submodule ℂ E, IsClosed (N : Set E) → (∀ g, ∀ x ∈ N, π g x ∈ N) →
      (∀ h, ∀ x ∈ N, σ h x ∈ N) → N = ⊥ ∨ N = ⊤) →
    (∃ T : Finset ι, fixedSpace π (kpOutsideLevel K T) ≠ ⊥) →
    ∀ (V : Type) [Fintype V] (v : V ↪ ι),
    let e := RestrictedProduct.mulSingleMonoidHom K
    let τ := fun i => π.comp (e i)
    (∀ i ∉ Set.range v, fixedSpace (τ i) (K i) ≠ ⊥ ∧
      ∀ g, ∃ c : ℂ, heckeOp (τ i) (K i) g = c • 1) →
    let P := (fixedSpace π (kpOutsideLevel K (Set.range v))).starProjection
    P ≠ 0 ∧ P ∘L P = P ∧ (∀ h, Commute P (σ h)) ∧ (∀ w g, Commute P (τ (v w) g)) ∧
      ∀ g, ∃ c : ℂ, P * π g * P = c •
        (((Finset.univ : Finset V).toList.map fun w => τ (v w) (g (v w))).prod * P)

end Langlands.KazhdanPatterson
