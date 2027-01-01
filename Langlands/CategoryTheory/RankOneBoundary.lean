import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Boundary cancellation with two Jacquet layers

An abstract form of the rank-one calculation for a terminal quotient.
The middle functor of the two-layer sequence can be a nonsplit extension.
-/

open CategoryTheory

universe u v u' v'

namespace Langlands.CategoryTheory

/-- The comparison from the open layer is invertible after passage to the
terminal quotient, and the transported second counit kills the next unit. -/
def RankOneBoundaryStatement : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Preadditive C]
    (B : Type u') [Category.{v'} B] [Preadditive B]
    (p : C ⥤ B) (i : B ⥤ C) (W : B ⥤ B)
    [p.Additive] [i.Additive] [W.Additive]
    (a : p ⊣ i) (b : W ⋙ i ⊣ p) (s : W ⋙ W ≅ 𝟭 B)
    (_ : ∀ Y, W.map (s.hom.app Y) = s.hom.app (W.obj Y))
    (κ : W ⟶ i ⋙ p)
    (_ : ∀ Y, κ.app Y = b.unit.app (W.obj Y) ≫ p.map (i.map (s.hom.app Y)))
    (_ : ∀ Y, κ.app Y ≫ a.counit.app Y = 0)
    (_ : ∀ Y, Mono (κ.app Y))
    (_ : ∀ Y Z (f : Z ⟶ p.obj (i.obj Y)), f ≫ a.counit.app Y = 0 →
      ∃ g : Z ⟶ W.obj Y, g ≫ κ.app Y = f)
    (_ : ∀ Y, Epi (a.counit.app Y))
    (_ : ∀ Y Z (f : p.obj (i.obj Y) ⟶ Z), κ.app Y ≫ f = 0 →
      ∃ g : Y ⟶ Z, a.counit.app Y ≫ g = f)
    (_ : ∀ δ : 𝟭 B ⟶ W, δ = 0)
    (_ : ∀ X, Mono (a.unit.app X))
    (F : C ⥤ C) (π : p ⋙ i ⟶ F)
    (_ : ∀ X, a.unit.app X ≫ π.app X = 0)
    (_ : ∀ X, Epi (π.app X))
    (_ : ∀ X Z (f : i.obj (p.obj X) ⟶ Z), a.unit.app X ≫ f = 0 →
      ∃ g : F.obj X ⟶ Z, π.app X ≫ g = f),
    ∃ θ : p ⋙ W ≅ F ⋙ p,
      (∀ X, θ.hom.app X = κ.app (p.obj X) ≫ p.map (π.app X)) ∧
      ∀ X, a.unit.app (F.obj X) ≫ i.map (θ.inv.app X) ≫ b.counit.app X = 0

end Langlands.CategoryTheory
