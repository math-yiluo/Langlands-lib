import Mathlib.CategoryTheory.Category.Basic

/-! # Substitution in a composite -/

namespace CategoryTheory

/-- Equations `x = y ≫ z` and `z = w` give `x = y ≫ w`. -/
theorem eq_comp_of_eq_comp_of_eq {C : Type*} [Category C] {X Y Z : C}
    {x : X ⟶ Z} {y : X ⟶ Y} {z w : Y ⟶ Z} (h₁ : x = y ≫ z) (h₂ : z = w) : x = y ≫ w :=
  h₂ ▸ h₁

end CategoryTheory
