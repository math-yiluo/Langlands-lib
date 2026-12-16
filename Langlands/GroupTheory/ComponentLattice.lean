import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.Index

/-! # Lattices over a finitely generated component group -/

namespace Langlands.GroupTheory

universe u v w

/-- A torsion-free subgroup stable under `σ` whose image has finite index
in the component group. When the kernel of `c` is torsion, the projection
is injective on such a subgroup. -/
def IsComponentLattice {P : Type u} [CommGroup P] {B : Type v} [CommGroup B]
    (c : P →* B) (σ : P ≃* P) (L : Subgroup P) : Prop :=
  IsMulTorsionFree L ∧ L.map σ.toMonoidHom = L ∧ (L.map c).FiniteIndex

/-- Existence, common refinement and refinement inside the kernel of a
finite-order character for lattices over a component group. -/
def ComponentLatticeStatement : Prop :=
  ∀ (P : Type u) [CommGroup P] (B : Type v) [CommGroup B] [Group.FG B]
    (σ : P ≃* P) (σB : B ≃* B) (c : P →* B),
    Function.Surjective c → (∀ h, c (σ h) = σB (c h)) →
    (∀ h, c h = 1 → IsOfFinOrder h) →
    (∃ L : Subgroup P, IsComponentLattice c σ L) ∧
    ∀ L : Subgroup P, IsComponentLattice c σ L →
      Group.FG L ∧ Function.Injective (c.comp L.subtype) ∧
      (∀ L' : Subgroup P, IsComponentLattice c σ L' →
        IsComponentLattice c σ (L ⊓ L') ∧ ((L ⊓ L').subgroupOf L).FiniteIndex) ∧
      ∀ (D : Type w) [CommGroup D] (χ : P →* D),
        IsOfFinOrder χ → (∀ h, χ (σ h) = χ h) →
        IsComponentLattice c σ (L ⊓ χ.ker) ∧ ((L ⊓ χ.ker).subgroupOf L).FiniteIndex

end Langlands.GroupTheory
