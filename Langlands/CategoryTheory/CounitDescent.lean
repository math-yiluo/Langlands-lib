import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

/-! # Descent of a prescribed isomorphism from induced objects -/

open CategoryTheory CategoryTheory.Limits

namespace Langlands.CategoryTheory.AdjunctionLift

universe vA vB vZ uA uB uZ

/-- Naturality on all morphisms between objects of the image, including
morphisms that need not lift to the domain of `i`. -/
def NaturalOnImage {A : Type uA} {B : Type uB} {Z : Type uZ}
    [Category.{vA} A] [Category.{vB} B] [Category.{vZ} Z]
    {i : B ⥤ A} {F E : A ⥤ Z} (γ : i ⋙ F ≅ i ⋙ E) : Prop :=
  ∀ (Y W : B) (f : i.obj Y ⟶ i.obj W),
    F.map f ≫ γ.hom.app W = γ.hom.app Y ≫ E.map f

/-- The target category may be arbitrary. Only the source needs a presentation
by induced objects, and only coequalizers need to be preserved. -/
def CounitDescentStatement : Prop :=
  ∀ {A : Type uA} {B : Type uB} {Z : Type uZ}
    [Category.{vA} A] [Category.{vB} B] [Category.{vZ} Z]
    [IsRegularEpiCategory A] {i : B ⥤ A} {r : A ⥤ B} (a : i ⊣ r) [r.Faithful]
    {F E : A ⥤ Z} [PreservesColimitsOfShape WalkingParallelPair F]
    [PreservesColimitsOfShape WalkingParallelPair E] (γ : i ⋙ F ≅ i ⋙ E),
    (NaturalOnImage γ ↔ ∀ W : B,
      F.map (a.counit.app (i.obj W)) ≫ γ.hom.app W =
        γ.hom.app (r.obj (i.obj W)) ≫ E.map (a.counit.app (i.obj W))) ∧
    (NaturalOnImage γ ↔ ∃! β : F ≅ E, Functor.isoWhiskerLeft i β = γ)

end Langlands.CategoryTheory.AdjunctionLift
