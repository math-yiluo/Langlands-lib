import Langlands.Correspondence.Laumon.GeometricPointCoefficientSections
import Langlands.Correspondence.Laumon.StrictlyHenselianProEtaleSections
import Langlands.Correspondence.Laumon.StrictTargetTraitUnit

/-!
# Derived coefficient sections at a strictly henselian closed point

For a geometric point `s` over the closed point of a strictly henselian local scheme, the
derived coefficient sections of a complex agree with the derived coefficient sections of
its pullback along `s`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The unit of `s^* ⊣ s_*` induces the comparison of coefficient sections over a strictly
henselian local scheme with those of the pullback to its geometric closed point. -/
def strictlyHenselianCoefficientSectionsIso
    {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
    {F : Type u} [Field F] [IsAlgClosed F] (s : Spec (.of F) ⟶ Spec (.of A))
    (hs : s (IsLocalRing.closedPoint F) = IsLocalRing.closedPoint A) :
    condensedRingCoefficientSections Λ (Spec (.of A)) ≅
      (s)^*⟦Λ⟧ ⋙ condensedRingCoefficientSections Λ (Spec (.of F)) := by
  let G := condensedRingCoefficientSections Λ (Spec (.of A))
  let f := (s)^*⟦Λ⟧
  let g := (s)_*⟦Λ⟧
  let unit : G ⟶ (f ⋙ g) ⋙ G :=
    G.leftUnitor.inv ≫ Functor.whiskerRight (upperStarLowerStarAdjunction Λ s).unit G
  have hUnit (M) : IsIso (unit.app M) := by
    change IsIso (𝟙 _ ≫ G.map ((upperStarLowerStarAdjunction Λ s).unit.app M))
    rw [Category.id_comp]
    exact isIso_coefficientSections_unit Λ s hs M
  have : IsIso unit := NatIso.isIso_of_isIso_app unit
  exact asIso unit ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft f (lowerStarCompCoefficientSectionsIso Λ s)

/-- Derived coefficient sections of the pullback to a strictly henselian geometric closed
point agree with the derived coefficient sections on the strictly henselian local scheme. -/
def strictlyHenselianDerivedCoefficientSectionsIso
    {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
    {F : Type u} [Field F] [IsAlgClosed F] (s : Spec (.of F) ⟶ Spec (.of A))
    (hs : s (IsLocalRing.closedPoint F) = IsLocalRing.closedPoint A) :
    L((s)^*⟦Λ⟧) ⋙ (condensedRingCoefficientSections Λ (Spec (.of F))).rightDerivedFunctor ≅
      (condensedRingCoefficientSections Λ (Spec (.of A))).rightDerivedFunctor := by
  have : Projective (Mod.regular (condensedRingObj Λ (Spec (.of F)))) :=
    projective_regular_of_isSepClosed (k := F) _
  let f := (s)^*⟦Λ⟧
  let G := condensedRingCoefficientSections Λ (Spec (.of F))
  let e := Functor.rightDerivedFunctorNatIso (strictlyHenselianCoefficientSectionsIso Λ s hs) ≪≫
    Functor.rightDerivedFunctorCompIsoOfExact f G ≪≫
    Functor.isoWhiskerRight (f.rightDerivedFunctorIsoMapDerivedCategory ≪≫
      (leftDerivedUpperStarIsoMapDerivedCategory Λ s).symm) G.rightDerivedFunctor
  exact e.symm

/-- Derived coefficient sections are unchanged by pullback along a scheme isomorphism. -/
def derivedCoefficientSectionsUpperStarIsoOfIsIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))) :
    (condensedRingCoefficientSections Λ X).rightDerivedFunctor.obj (L((f)^*⟦Λ⟧).obj B) ≅
      (condensedRingCoefficientSections Λ Y).rightDerivedFunctor.obj B := by
  have h := isIso_derivedUpperStarLowerStarAdjunction_unit_of_isIso Λ f
  exact ((rightDerivedLowerStarCompCoefficientSectionsIso Λ f).app _).symm ≪≫
    (condensedRingCoefficientSections Λ Y).rightDerivedFunctor.mapIso
      (asIso ((derivedUpperStarLowerStarAdjunction Λ f).unit.app B)).symm

end Langlands.Henniart.Laumon
