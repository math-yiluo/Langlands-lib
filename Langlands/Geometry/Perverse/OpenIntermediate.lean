import Langlands.Geometry.Perverse.OpenHeart
import Langlands.Geometry.Perverse.IntermediateExtension

/-! # Intermediate extension on the middle perverse heart of a scheme -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- `I` is an intermediate extension with a normalized image presentation. -/
def IsOpenIntermediate {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (J : C ⥤ D) (I : D ⥤ C) : Prop :=
  IsIntermediateExtension J I ∧
  ∃ (L R : D ⥤ C) (a : L ⊣ J) (b : J ⊣ R) (π : L ⟶ I) (ι : I ⟶ R),
    IsIso a.unit ∧ IsIso b.counit ∧ ∀ Y : D, Epi (π.app Y) ∧ Mono (ι.app Y) ∧
      a.unit.app Y ≫ J.map (π.app Y ≫ ι.app Y) ≫ b.counit.app Y = 𝟙 Y

/-- For an open immersion, middle extension on perverse sheaves exists
and has the boundary and simplicity properties of `IsIntermediateExtension`. -/
def OpenIntermediateStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X U : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (j : U ⟶ X) [IsOpenImmersion j],
    ∃ (h : PreservesHeart ℓ j) (I : Heart ℓ U ⥤ Heart ℓ X),
      IsOpenIntermediate (restrictHeart ℓ j h) I

end Langlands.Geometry.Perverse
