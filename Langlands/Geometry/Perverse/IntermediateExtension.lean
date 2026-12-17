import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Simple

/-! # Intermediate extension for a restriction functor with two fully faithful adjoints -/

noncomputable section

universe u₁ u₂ v₁ v₂

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Geometry.Perverse

/-- No maps in either direction between `X` and objects killed by restriction. -/
def NoBoundary {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [HasZeroMorphisms C] (J : C ⥤ D) (X : C) : Prop :=
  ∀ Z : C, IsZero (J.obj Z) → (∀ f : Z ⟶ X, f = 0) ∧ (∀ g : X ⟶ Z, g = 0)

/-- The fully faithful extension functor, its boundary characterization and the
simple object criterion away from the kernel of `J`. -/
def IsIntermediateExtension {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (J : C ⥤ D) (I : D ⥤ C) : Prop :=
  Nonempty (I ⋙ J ≅ 𝟭 D) ∧ I.Full ∧ I.Faithful ∧
    (∀ Y : D, NoBoundary J (I.obj Y)) ∧
    (∀ X : C, NoBoundary J X → Nonempty (X ≅ I.obj (J.obj X))) ∧
    (∀ Y : D, Simple Y → Simple (I.obj Y)) ∧
    ∀ X : C, Simple X ∧ ¬ IsZero (J.obj X) ↔ NoBoundary J X ∧ Simple (J.obj X)

/-- In abelian categories the intermediate extension is the image of the
comparison from the left to the right adjoint, normalized by the unit and
counit. The epimorphism and monomorphism specify this image factorization. -/
def IntermediateExtensionStatement : Prop :=
  ∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D]
    [Abelian C] [Abelian D] (J : C ⥤ D) (L R : D ⥤ C) (a : L ⊣ J) (b : J ⊣ R)
    [IsIso a.unit] [IsIso b.counit],
    ∃ (I : D ⥤ C) (π : L ⟶ I) (ι : I ⟶ R),
      (∀ Y : D, Epi (π.app Y) ∧ Mono (ι.app Y) ∧
        a.unit.app Y ≫ J.map (π.app Y ≫ ι.app Y) ≫ b.counit.app Y = 𝟙 Y) ∧
      IsIntermediateExtension J I

end Langlands.Geometry.Perverse
