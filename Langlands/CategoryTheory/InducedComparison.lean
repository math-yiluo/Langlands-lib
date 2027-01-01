import Langlands.CategoryTheory.AdjunctionLift
import Langlands.CategoryTheory.CounitDescent

/-! # Recognizing compatible lifts by morphisms between induced objects -/

open CategoryTheory

namespace Langlands.CategoryTheory.AdjunctionLift

universe vA vB vA' vB' uA uB uA' uB'

section
variable {A : Type uA} {B : Type uB} {A' : Type uA'} {B' : Type uB'}
  [Category.{vA} A] [Category.{vB} B] [Category.{vA'} A'] [Category.{vB'} B']
  {i : B ⥤ A} {i' : B' ⥤ A'} {F E : A' ⥤ A} {Fb Eb : B' ⥤ B}
  (φF : Fb ⋙ i ≅ i' ⋙ F) (φE : Eb ⋙ i ≅ i' ⋙ E) (α : Fb ≅ Eb)

/-- The prescribed comparison on the objects in the image of the left adjoint. -/
def inducedComparison : i' ⋙ F ≅ i' ⋙ E :=
  φF.symm ≪≫ Functor.isoWhiskerRight α i ≪≫ φE

/-- Naturality on *every* morphism between induced objects. -/
def RespectsInducedMaps : Prop :=
  NaturalOnImage (inducedComparison φF φE α)

end

/-- Tests for the induction–restriction action. The presentation hypothesis is
needed only to extend the comparison from induced objects to the whole category. -/
def InducedComparisonStatement : Prop :=
  ∀ {A : Type uA} {B : Type uB} {A' : Type uA'} {B' : Type uB'}
    [Category.{vA} A] [Category.{vB} B] [Category.{vA'} A'] [Category.{vB'} B']
    {i : B ⥤ A} {r : A ⥤ B} {i' : B' ⥤ A'} {r' : A' ⥤ B'}
    (a : i ⊣ r) (a' : i' ⊣ r') {F E : A' ⥤ A} {Fb Eb : B' ⥤ B}
    (φF : Fb ⋙ i ≅ i' ⋙ F) (ψF : F ⋙ r ≅ r' ⋙ Fb)
    (φE : Eb ⋙ i ≅ i' ⋙ E) (ψE : E ⋙ r ≅ r' ⋙ Eb) (α : Fb ≅ Eb),
    CounitCompat a a' φF ψF → CounitCompat a a' φE ψE →
    let γ := inducedComparison φF φE α
    (Intertwines φF ψF φE ψE α ↔ ∀ Z : B',
      F.map (a'.counit.app (i'.obj Z)) ≫ γ.hom.app Z =
        γ.hom.app (r'.obj (i'.obj Z)) ≫ E.map (a'.counit.app (i'.obj Z))) ∧
    (Intertwines φF ψF φE ψE α ↔ RespectsInducedMaps φF φE α) ∧
    (∀ β : F ≅ E, IsLift φF ψF φE ψE α β ↔ Functor.isoWhiskerLeft i' β = γ) ∧
    (IsRegularEpiCategory A → r.Faithful →
      (RespectsInducedMaps φF φE α ↔ ∃! β : F ≅ E, Functor.isoWhiskerLeft i' β = γ))

end Langlands.CategoryTheory.AdjunctionLift
