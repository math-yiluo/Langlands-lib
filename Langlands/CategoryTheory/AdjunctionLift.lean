import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

/-! # Lifting a prescribed natural isomorphism across two adjunctions -/

open CategoryTheory

namespace Langlands.CategoryTheory.AdjunctionLift

universe vA vB vA' vB' uA uB uA' uB'

section Squares

variable {A : Type uA} {B : Type uB} {A' : Type uA'} {B' : Type uB'}
  [Category.{vA} A] [Category.{vB} B] [Category.{vA'} A'] [Category.{vB'} B']
  {i : B ⥤ A} {r : A ⥤ B} {i' : B' ⥤ A'} {r' : A' ⥤ B'}
  {H F E : A' ⥤ A} {Hb Fb Eb : B' ⥤ B}

/-- Component of the comparison from `T Hb` to `Hb T'`. -/
def sigma (φ : Hb ⋙ i ≅ i' ⋙ H) (ψ : H ⋙ r ≅ r' ⋙ Hb) (Y : B') :
    r.obj (i.obj (Hb.obj Y)) ⟶ Hb.obj (r'.obj (i'.obj Y)) :=
  r.map (φ.hom.app Y) ≫ ψ.hom.app (i'.obj Y)

/-- The counit of the target adjunction agrees with the transported source counit. -/
def CounitCompat (a : i ⊣ r) (a' : i' ⊣ r')
    (φ : Hb ⋙ i ≅ i' ⋙ H) (ψ : H ⋙ r ≅ r' ⋙ Hb) : Prop :=
  ∀ X : A', i.map (ψ.hom.app X) ≫ φ.hom.app (r'.obj X) ≫ H.map (a'.counit.app X) =
    a.counit.app (H.obj X)

/-- The corresponding condition on the units. -/
def UnitCompat (a : i ⊣ r) (a' : i' ⊣ r')
    (φ : Hb ⋙ i ≅ i' ⋙ H) (ψ : H ⋙ r ≅ r' ⋙ Hb) : Prop :=
  ∀ Y : B', a.unit.app (Hb.obj Y) ≫ sigma φ ψ Y = Hb.map (a'.unit.app Y)

/-- Intertwining of the two comparisons on each object of the base. -/
def Intertwines (φF : Fb ⋙ i ≅ i' ⋙ F) (ψF : F ⋙ r ≅ r' ⋙ Fb)
    (φE : Eb ⋙ i ≅ i' ⋙ E) (ψE : E ⋙ r ≅ r' ⋙ Eb) (α : Fb ≅ Eb) : Prop :=
  ∀ Y : B', sigma φF ψF Y ≫ α.hom.app (r'.obj (i'.obj Y)) =
    r.map (i.map (α.hom.app Y)) ≫ sigma φE ψE Y

/-- Both squares use the specified comparison maps and the specified base isomorphism. -/
def IsLift (φF : Fb ⋙ i ≅ i' ⋙ F) (ψF : F ⋙ r ≅ r' ⋙ Fb)
    (φE : Eb ⋙ i ≅ i' ⋙ E) (ψE : E ⋙ r ≅ r' ⋙ Eb) (α : Fb ≅ Eb) (β : F ≅ E) : Prop :=
  (∀ Y : B', φF.hom.app Y ≫ β.hom.app (i'.obj Y) = i.map (α.hom.app Y) ≫ φE.hom.app Y) ∧
  (∀ X : A', r.map (β.hom.app X) ≫ ψE.hom.app X = ψF.hom.app X ≫ α.hom.app (r'.obj X))

end Squares

/-- Regular epimorphic counits suffice for full faithfulness of the comparison.
In a category where epis are regular, faithfulness of the right adjoint suffices. -/
def Presentation : Prop :=
  ∀ {A : Type uA} {B : Type uB} [Category.{vA} A] [Category.{vB} B]
    {i : B ⥤ A} {r : A ⥤ B} (a : i ⊣ r),
    (IsRegularEpiCategory A → r.Faithful → ∀ X : A, IsRegularEpi (a.counit.app X)) ∧
    ((∀ X : A, IsRegularEpi (a.counit.app X)) →
      (Monad.comparison a).Full ∧ (Monad.comparison a).Faithful)

/-- The mate of the forward left comparison is the inverse right comparison
precisely when either of the component tests holds. -/
def Mates : Prop :=
  ∀ {A : Type uA} {B : Type uB} {A' : Type uA'} {B' : Type uB'}
    [Category.{vA} A] [Category.{vB} B] [Category.{vA'} A'] [Category.{vB'} B']
    {i : B ⥤ A} {r : A ⥤ B} {i' : B' ⥤ A'} {r' : A' ⥤ B'}
    (a : i ⊣ r) (a' : i' ⊣ r') {H : A' ⥤ A} {Hb : B' ⥤ B}
    (φ : Hb ⋙ i ≅ i' ⋙ H) (ψ : H ⋙ r ≅ r' ⋙ Hb),
    (mateEquiv a' a φ.hom = ψ.inv ↔ CounitCompat a a' φ ψ) ∧
    (mateEquiv a' a φ.hom = ψ.inv ↔ UnitCompat a a' φ ψ)

/-- Necessity is formal. For sufficiency only the target comparison functor
needs to be fully faithful. -/
def Criterion : Prop :=
  ∀ {A : Type uA} {B : Type uB} {A' : Type uA'} {B' : Type uB'}
    [Category.{vA} A] [Category.{vB} B] [Category.{vA'} A'] [Category.{vB'} B']
    {i : B ⥤ A} {r : A ⥤ B} {i' : B' ⥤ A'} {r' : A' ⥤ B'}
    {F E : A' ⥤ A} {Fb Eb : B' ⥤ B}
    (φF : Fb ⋙ i ≅ i' ⋙ F) (ψF : F ⋙ r ≅ r' ⋙ Fb)
    (φE : Eb ⋙ i ≅ i' ⋙ E) (ψE : E ⋙ r ≅ r' ⋙ Eb) (α : Fb ≅ Eb),
    (∀ β : F ≅ E, IsLift φF ψF φE ψE α β → Intertwines φF ψF φE ψE α) ∧
    (∀ (a : i ⊣ r) (a' : i' ⊣ r'),
      (Monad.comparison a).Full → (Monad.comparison a).Faithful →
      CounitCompat a a' φF ψF → CounitCompat a a' φE ψE → Intertwines φF ψF φE ψE α →
      ∃! β : F ≅ E, IsLift φF ψF φE ψE α β)

/-- Lifting across adjunctions, including the presentation and mate tests. -/
def Statement : Prop :=
  Presentation.{vA,vB,uA,uB} ∧ Mates.{vA,vB,vA',vB',uA,uB,uA',uB'} ∧
    Criterion.{vA,vB,vA',vB',uA,uB,uA',uB'}

end Langlands.CategoryTheory.AdjunctionLift
