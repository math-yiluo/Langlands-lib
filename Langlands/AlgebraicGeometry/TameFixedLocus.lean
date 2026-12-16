import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Fixed points of a tame automorphism of a smooth proper family -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry

/-- The equalizer of a finite order automorphism and the identity in a smooth
proper family is smooth and proper if the order is invertible on the base.
Its image is clopen and detects fixed points over algebraically closed fields. -/
def TameFixedLocusStatement : Prop :=
  ∀ {S : Scheme.{u}} (Y : Over S) [Smooth Y.hom] [IsProper Y.hom]
    (σ : Aut Y) (n : ℕ), 0 < n → σ ^ n = 1 → IsUnit (n : Γ(S, ⊤)) →
    let q := (equalizer σ.asIso.hom (𝟙 Y)).hom
    Smooth q ∧ IsProper q ∧ IsClopen (Set.range q) ∧
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S),
        Set.range s ⊆ Set.range q ↔
          ∃ y : Spec (CommRingCat.of Ω) ⟶ Y.left, y ≫ Y.hom = s ∧ y ≫ σ.asIso.hom.left = y

end Langlands.AlgebraicGeometry
