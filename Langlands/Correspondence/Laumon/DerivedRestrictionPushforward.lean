import Langlands.Correspondence.Laumon.NearbyCycleCoefficients
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullUnit
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PullbackComparisonOfAcyclic

/-!
# Restriction of scalars and derived pro-étale pushforward
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.DerivedCone

open Functor DerivedCategory

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  [Abelian C] [Abelian C'] [Abelian D] [Abelian D']
  [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D] [HasDerivedCategory D']
  [HasKInjectiveResolutions C] [HasKInjectiveResolutions C']
  {F : C ⥤ D} {F' : C' ⥤ D'} [F.Additive] [F'.Additive]
  {P : C' ⥤ C} {S : D' ⥤ D} [P.Additive] [S.Additive]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]

/-- The comparison of right derived functors characterized by the computation units is the
right derived pullback map, with the exact functor on the target applied levelwise. -/
theorem rightDerivedRestriction_eq
    (k : F' ⋙ S ⟶ P ⋙ F)
    {δ : F'.rightDerivedFunctor ⋙ S.mapDerivedCategory ⟶
      P.mapDerivedCategory ⋙ F.rightDerivedFunctor}
    (hδ : ∀ K : HomotopyCategory C' (.up ℤ),
      S.mapDerivedCategory.map (F'.rightDerivedFunctorUnit.app K) ≫ δ.app (Qh.obj K) =
        S.mapDerivedCategoryFactorsh.hom.app ((F'.mapHomotopyCategory (.up ℤ)).obj K) ≫
          Qh.map ((NatTrans.mapHomotopyCategorySquare k (.up ℤ)).app K) ≫
          F.rightDerivedFunctorUnit.app ((P.mapHomotopyCategory (.up ℤ)).obj K) ≫
          F.rightDerivedFunctor.map (P.mapDerivedCategoryFactorsh.inv.app K)) :
    δ = (rightDerivedFunctorCompMapDerivedCategoryIso F' S).inv ≫
      rightDerivedPullback P k := by
  refine (F'.rightDerivedFunctor ⋙ S.mapDerivedCategory).rightDerived_ext
    (rightDerivedFunctorCompMapDerivedCategoryUnit F' S)
    (HomotopyCategory.quasiIso C' (.up ℤ)) _ _ _ (NatTrans.ext (funext fun K => ?_))
  simp only [NatTrans.comp_app, whiskerLeft_app]
  have h := rightDerivedFunctorCompMapDerivedCategoryIso_hom_fac F' S K
  rw [← h]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc, h, rightDerivedFunctorCompMapDerivedCategoryUnit_app', Category.assoc, hδ,
    Iso.inv_hom_id_app_assoc]
  obtain ⟨I, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  rw [rightDerivedPullback_fac_app, NatTrans.mapHomotopyCategorySquare_app_quotient_obj]
  rfl

end Langlands.DerivedCone

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

local instance (Z : Scheme.{u}) : SymmetricCategory (Sheaf (ProEt.topology Z) Ab.{u + 1}) :=
  Langlands.Henniart.Laumon.proEtSheafSymmetricCategory Z

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The non-flat pullback comparison is the mate of the restriction-of-scalars comparison
for derived pullbacks. -/
theorem mateEquiv_derivedUpperStarExtendScalarsIso_hom :
    mateEquiv (Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a Y))
        (Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a X))
        (derivedUpperStarExtendScalarsIso a f).hom =
      (derivedComapLeftDerivedUpperStarIso a f).hom :=
  mateEquiv_eq_of_unit _ _ _ _
    (upperStar_map_unit_comp_derivedComapLeftDerivedUpperStarIso_hom_app a f)

/-- Restriction of scalars commutes with the total derived pushforward, by conjugation of the
pullback comparison along the two composite adjunctions. -/
def derivedLowerStarRestrictionIso :
    R((f)_*⟦Λ'⟧) ⋙ D(Mod.comap (coefficientMap a Y)) ≅
      D(Mod.comap (coefficientMap a X)) ⋙ R((f)_*⟦Λ⟧) :=
  conjugateIsoEquiv
    ((Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a Y)).comp
      (derivedUpperStarLowerStarAdjunction Λ' f))
    ((derivedUpperStarLowerStarAdjunction Λ f).comp
      (Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap a X)))
    (derivedUpperStarExtendScalarsIso a f)

/-- The direct-image comparison is also the mate of the restriction comparison of the exact
pullbacks, for the derived pullback-pushforward adjunctions. -/
theorem derivedLowerStarRestrictionIso_hom_eq_mateEquiv :
    (derivedLowerStarRestrictionIso a f).hom =
      mateEquiv (derivedUpperStarLowerStarAdjunction Λ' f)
        (derivedUpperStarLowerStarAdjunction Λ f) (derivedComapLeftDerivedUpperStarIso a f).hom := by
  unfold derivedLowerStarRestrictionIso
  rw [conjugateIsoEquiv_apply_hom, conjugateEquiv_comp_eq_mateEquiv_mateEquiv,
    mateEquiv_derivedUpperStarExtendScalarsIso_hom]

private theorem restriction_unit_square
    (N : Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ' Y)) :
    (Mod.comap (coefficientMap a Y)).map ((upperStarLowerStarAdjunction Λ' f).unit.app N) ≫
        (comapLowerStarIso a f).hom.app ((f)^*⟦Λ'⟧.obj N) =
      (upperStarLowerStarAdjunction Λ f).unit.app ((Mod.comap (coefficientMap a Y)).obj N) ≫
        (f)_*⟦Λ⟧.map ((comapUpperStarIso a f).inv.app N) := by
  have h := unit_mateEquiv (upperStarLowerStarAdjunction Λ' f)
    (upperStarLowerStarAdjunction Λ f) (comapUpperStarIso a f).inv N
  rw [(Adjunction.isMateSquare_iff _ _ _ _).1
    (isMateSquare_comapUpperStarIso_comapLowerStarIso a f)] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The derived comparison agrees with the underived comparison on homotopy-category objects,
through the computation units of the right derived functors. -/
theorem derivedLowerStarRestrictionIso_hom_app_Qh
    (K : HomotopyCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ' X))
      (ComplexShape.up ℤ)) :
    D(Mod.comap (coefficientMap a Y)).map (((f)_*⟦Λ'⟧).rightDerivedFunctorUnit.app K) ≫
      (derivedLowerStarRestrictionIso a f).hom.app (DerivedCategory.Qh.obj K) =
    (Mod.comap (coefficientMap a Y)).mapDerivedCategoryFactorsh.hom.app
        ((((f)_*⟦Λ'⟧).mapHomotopyCategory _).obj K) ≫
      DerivedCategory.Qh.map
        ((NatTrans.mapHomotopyCategorySquare (comapLowerStarIso a f).hom _).app K) ≫
      ((f)_*⟦Λ⟧).rightDerivedFunctorUnit.app
        (((Mod.comap (coefficientMap a X)).mapHomotopyCategory _).obj K) ≫
      R((f)_*⟦Λ⟧).map ((Mod.comap (coefficientMap a X)).mapDerivedCategoryFactorsh.inv.app K) := by
  rw [derivedLowerStarRestrictionIso_hom_eq_mateEquiv]
  exact Adjunction.map_app_mateEquiv_app
    ((upperStarLowerStarAdjunction Λ f).mapHomotopyCategory (ComplexShape.up ℤ))
    ((upperStarLowerStarAdjunction Λ' f).mapHomotopyCategory (ComplexShape.up ℤ))
    (NatTrans.mapHomotopyCategorySquare (comapUpperStarIso a f).inv _)
    (NatTrans.mapHomotopyCategorySquare (comapLowerStarIso a f).hom _)
    (Adjunction.mapHomotopyCategory_unit_square (upperStarLowerStarAdjunction Λ f)
      (upperStarLowerStarAdjunction Λ' f) _ _ (restriction_unit_square a f))
    (derivedUpperStarLowerStarAdjunction Λ f) (derivedUpperStarLowerStarAdjunction Λ' f)
    ((f)^*⟦Λ⟧).leftDerivedFunctorCounit ((f)_*⟦Λ⟧).rightDerivedFunctorUnit
    ((f)^*⟦Λ'⟧).leftDerivedFunctorCounit ((f)_*⟦Λ'⟧).rightDerivedFunctorUnit
    (((upperStarLowerStarAdjunction Λ f).mapHomotopyCategory (ComplexShape.up ℤ)).derivedη_fac_app
      (HomotopyCategory.quasiIso _ _) ((f)^*⟦Λ⟧).leftDerivedFunctorCounit
      ((f)_*⟦Λ⟧).rightDerivedFunctorUnit)
    (((upperStarLowerStarAdjunction Λ' f).mapHomotopyCategory (ComplexShape.up ℤ)).derivedε_fac_app
      (HomotopyCategory.quasiIso _ _) ((f)^*⟦Λ'⟧).leftDerivedFunctorCounit
      ((f)_*⟦Λ'⟧).rightDerivedFunctorUnit)
    (Mod.comap (coefficientMap a Y)).mapDerivedCategoryFactorsh
    (Mod.comap (coefficientMap a X)).mapDerivedCategoryFactorsh _
    (Functor.leftDerivedFunctorRestrictIso_hom_app_Qh_obj_comp (comapUpperStarIso a f).symm) K

/-- The direct-image comparison is the right derived pullback map induced by
`comapLowerStarIso`, using the exact restriction of scalars on the target. -/
theorem derivedLowerStarRestrictionIso_hom_eq_rightDerivedPullback :
    (derivedLowerStarRestrictionIso a f).hom =
      (Functor.rightDerivedFunctorCompMapDerivedCategoryIso ((f)_*⟦Λ'⟧)
        (Mod.comap (coefficientMap a Y))).inv ≫
        Functor.rightDerivedPullback (Mod.comap (coefficientMap a X))
          (comapLowerStarIso a f).hom :=
  Langlands.DerivedCone.rightDerivedRestriction_eq (comapLowerStarIso a f).hom
    (derivedLowerStarRestrictionIso_hom_app_Qh a f)

set_option maxHeartbeats 1000000 in
/-- The comparison on cochain complexes, through the computation units of the right
derived functors. -/
theorem derivedLowerStarRestrictionIso_hom_app_Q
    (K : CochainComplex (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ' X)) ℤ) :
    D(Mod.comap (coefficientMap a Y)).map (((f)_*⟦Λ'⟧).rightDerivedFunctorUnitQ K) ≫
        (derivedLowerStarRestrictionIso a f).hom.app (DerivedCategory.Q.obj K) ≫
        R((f)_*⟦Λ⟧).map ((Mod.comap (coefficientMap a X)).mapDerivedCategoryFactors.hom.app K) =
      (Mod.comap (coefficientMap a Y)).mapDerivedCategoryFactors.hom.app
          ((((f)_*⟦Λ'⟧).mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (comapLowerStarIso a f).hom _).app K) ≫
        ((f)_*⟦Λ⟧).rightDerivedFunctorUnitQ
          (((Mod.comap (coefficientMap a X)).mapHomologicalComplex (.up ℤ)).obj K) := by
  rw [derivedLowerStarRestrictionIso_hom_eq_rightDerivedPullback, NatTrans.comp_app]
  have h := Functor.rightDerivedFunctorUnitQ_rightDerivedFunctorCompMapDerivedCategoryIso_hom_app
    ((f)_*⟦Λ'⟧) (Mod.comap (coefficientMap a Y)) K
  rw [← cancel_epi ((Mod.comap (coefficientMap a Y)).mapDerivedCategoryFactors.inv.app
    ((((f)_*⟦Λ'⟧).mapHomologicalComplex (.up ℤ)).obj K))]
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]
  exact Functor.rightDerivedFunctorUnitQ_rightDerivedPullback_app
    (Mod.comap (coefficientMap a X)) (comapLowerStarIso a f).hom K

set_option maxHeartbeats 1000000 in
/-- The right derived pushforward on the restriction of a K-injective complex is computed
degreewise. -/
theorem isIso_lowerStar_rightDerivedFunctorUnitQ_comap
    (I : CochainComplex (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ' X)) ℤ)
    [I.IsKInjective] :
    IsIso (((f)_*⟦Λ⟧).rightDerivedFunctorUnitQ
      (((Mod.comap (coefficientMap a X)).mapHomologicalComplex (.up ℤ)).obj I)) := by
  have h := derivedLowerStarRestrictionIso_hom_app_Q a f I
  rw [Functor.rightDerivedFunctorUnitQ_eq] at h
  have : IsIso (DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex (comapLowerStarIso a f).hom _).app I)) :=
    Iso.isIso_hom (DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex (comapLowerStarIso a f) (.up ℤ)).app I))
  have hcomp : IsIso ((Mod.comap (coefficientMap a Y)).mapDerivedCategoryFactors.hom.app
          ((((f)_*⟦Λ'⟧).mapHomologicalComplex (.up ℤ)).obj I) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (comapLowerStarIso a f).hom _).app I) ≫
        ((f)_*⟦Λ⟧).rightDerivedFunctorUnitQ
          (((Mod.comap (coefficientMap a X)).mapHomologicalComplex (.up ℤ)).obj I)) := by
    rw [← h]
    infer_instance
  exact (isIso_comp_left_iff _ _).1 ((isIso_comp_left_iff _ _).1 hcomp)

end AlgebraicGeometry.ProEtale.CondensedRing
