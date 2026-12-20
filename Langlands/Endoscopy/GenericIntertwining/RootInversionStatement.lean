import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Products over root inversion sets for a composite

A finite subset `P` of an additive group is a positive system of `R = P ∪ -P`
when `P` and `-P` are disjoint; a root `β ∈ R` is positive if `β ∈ P` and
negative if `-β ∈ P`.  For two additive maps carrying `R₁` into `R₂` and `R₂`
into `R₃`, the statement compares the products of a function over the three
inversion sets of `w₁`, `w₂` (read on `R₁` through `w₁`) and `w₂ ∘ w₁`.
-/

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Pointwise

universe u v

/-- For positive systems `P₁, P₂, P₃` and additive maps `w₁, w₂` with
`w₁ (P₁ ∪ -P₁) ⊆ P₂ ∪ -P₂` and `w₂ (P₂ ∪ -P₂) ⊆ P₃ ∪ -P₃`, every function
`f` into a commutative group satisfies
`∏_{β>0, w₁β<0} f β · ∏_{w₁β>0, w₂w₁β<0} f β · (∏_{β>0, w₂w₁β<0} f β)⁻¹
  = ∏_{β>0, w₁β<0, w₂w₁β>0} f β · f (-β)`,
all products running over `β ∈ P₁ ∪ -P₁`. -/
def RootInversionProductStatement (V : Type u) [AddCommGroup V] [DecidableEq V]
    (M : Type v) [CommGroup M] : Prop :=
  ∀ (P₁ P₂ P₃ : Finset V), Disjoint P₁ (-P₁) → Disjoint P₂ (-P₂) → Disjoint P₃ (-P₃) →
    ∀ (w₁ w₂ : V →+ V), (∀ β ∈ P₁ ∪ -P₁, w₁ β ∈ P₂ ∪ -P₂) →
      (∀ β ∈ P₂ ∪ -P₂, w₂ β ∈ P₃ ∪ -P₃) → ∀ f : V → M,
        (∏ β ∈ (P₁ ∪ -P₁).filter (fun β => β ∈ P₁ ∧ -w₁ β ∈ P₂), f β) *
          (∏ β ∈ (P₁ ∪ -P₁).filter (fun β => w₁ β ∈ P₂ ∧ -w₂ (w₁ β) ∈ P₃), f β) *
          (∏ β ∈ (P₁ ∪ -P₁).filter (fun β => β ∈ P₁ ∧ -w₂ (w₁ β) ∈ P₃), f β)⁻¹ =
        ∏ β ∈ (P₁ ∪ -P₁).filter (fun β => β ∈ P₁ ∧ -w₁ β ∈ P₂ ∧ w₂ (w₁ β) ∈ P₃),
          f β * f (-β)

end Langlands.Endoscopy.GenericIntertwining
