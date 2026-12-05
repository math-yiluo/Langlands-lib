import Langlands.Shimura.PEL.HarrisTaylorCMGeometricSourceDerivedScalarChangeIsoHomAssoc
import Langlands.Shimura.PEL.HarrisTaylorCMGeometricSourceDerivedScalarChangeIsoInvAssoc
import Langlands.Shimura.PEL.HarrisTaylorCMGeometricSourceDerivedScalarChangeEvaluationSquare

/-! # Derived source changes of scalar-restricted exact geometric CM diagrams -/

noncomputable section

universe wC wS wK wL wM

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

private theorem singleComparison_square
    {CL CK CM DL DK DM : Type*}
    [Category* CL] [Category* CK] [Category* CM]
    [Category* DL] [Category* DK] [Category* DM]
    (SL : CL ⥤ DL) (SK : CK ⥤ DK) (SM : CM ⥤ DM)
    (R : CL ⥤ CM) (Q : CK ⥤ CM) (DR : DL ⥤ DM) (DQ : DK ⥤ DM)
    (sR : SL ⋙ DR ≅ R ⋙ SM) (sQ : SK ⋙ DQ ≅ Q ⋙ SM)
    {BL AL : CL} {BK AK : CK} {AL' : DL} {AK' : DK}
    (cL : BL ≅ AL) (cK : BK ≅ AK)
    (bL : AL' ≅ SL.obj AL) (bK : AK' ≅ SK.obj AK)
    (bLhom : AL' ⟶ SL.obj AL) (bKinv : SK.obj AK ⟶ AK')
    (hbL : bLhom = bL.hom) (hbK : bKinv = bK.inv)
    (eB : R.obj BL ≅ Q.obj BK) (eA : R.obj AL ≅ Q.obj AK)
    (cL' : SL.obj BL ⟶ AL') (cK' : SK.obj BK ⟶ AK')
    (eB' : DR.obj (SL.obj BL) ⟶ DQ.obj (SK.obj BK))
    (eA' : DR.obj AL' ⟶ DQ.obj AK')
    (hL : cL' = SL.map cL.hom ≫ bL.inv)
    (hK : cK' = SK.map cK.hom ≫ bK.inv)
    (hB : eB' = sR.hom.app BL ≫ SM.map eB.hom ≫ sQ.inv.app BK)
    (hA : eA' = DR.map bLhom ≫ sR.hom.app AL ≫ SM.map eA.hom ≫
      sQ.inv.app AK ≫ DQ.map bKinv)
    (h : R.map cL.hom ≫ eA.hom = eB.hom ≫ Q.map cK.hom) :
    DR.map cL' ≫ eA' = eB' ≫ DQ.map cK' := by
  rw [hL, hK, hB, hA, hbL, hbK]
  have hR : DR.map (SL.map cL.hom) ≫ sR.hom.app AL =
      sR.hom.app BL ≫ SM.map (R.map cL.hom) := sR.hom.naturality cL.hom
  have hQ : SM.map (Q.map cK.hom) ≫ sQ.inv.app AK =
      sQ.inv.app BK ≫ DQ.map (SK.map cK.hom) := sQ.inv.naturality cK.hom
  simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
  rw [reassoc_of% hR]
  rw [← SM.map_comp_assoc, h, SM.map_comp, Category.assoc]
  rw [reassoc_of% hQ]

private theorem comparisonSquare_comp
    {CL CK CM : Type*} [Category* CL] [Category* CK] [Category* CM]
    (R : CL ⥤ CM) (Q : CK ⥤ CM)
    {BL AL TL : CL} {BK AK TK : CK}
    (cL : BL ⟶ AL) (cK : BK ⟶ AK) (tL : AL ⟶ TL) (tK : AK ⟶ TK)
    (eB : R.obj BL ⟶ Q.obj BK) (eA : R.obj AL ⟶ Q.obj AK)
    (eT : R.obj TL ⟶ Q.obj TK)
    (hc : R.map cL ≫ eA = eB ≫ Q.map cK)
    (ht : R.map tL ≫ eT = eA ≫ Q.map tK) :
    R.map (cL ≫ tL) ≫ eT = eB ≫ Q.map (cK ≫ tK) := by
  rw [Functor.map_comp, Category.assoc, ht, ← Category.assoc, hc,
    Category.assoc, ← Functor.map_comp]

private theorem exactSingleComparison_square
    {CA CL CK CM : Type*}
    [Category* CA] [Category* CL] [Category* CK] [Category* CM]
    [Abelian CA] [Abelian CL] [Abelian CK] [Abelian CM]
    [HasDerivedCategory.{wC} CA] [HasDerivedCategory.{wL} CL]
    [HasDerivedCategory.{wK} CK] [HasDerivedCategory.{wM} CM]
    (FL : CA ⥤ CL) [FL.Additive] [PreservesFiniteLimits FL] [PreservesFiniteColimits FL]
    (FK : CA ⥤ CK) [FK.Additive] [PreservesFiniteLimits FK] [PreservesFiniteColimits FK]
    (R : CL ⥤ CM) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (Q : CK ⥤ CM) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (eA : FL ⋙ R ≅ FK ⋙ Q) (M : CA)
    {BL : CL} {BK : CK} (cL : BL ≅ FL.obj M) (cK : BK ≅ FK.obj M)
    (eB : R.obj BL ≅ Q.obj BK)
    (h : R.map cL.hom ≫ eA.hom.app M = eB.hom ≫ Q.map cK.hom) (d : ℤ) :
    R.mapDerivedCategory.map
        (((DerivedCategory.singleFunctor CL d).mapIso cL ≪≫
          ((FL.mapDerivedCategorySingleFunctor d).app M).symm).hom) ≫
        (Langlands.Cohomology.exactDerivedSquareIso FL FK R Q eA).hom.app
          ((DerivedCategory.singleFunctor CA d).obj M) =
      (((R.mapDerivedCategorySingleFunctor d).app BL ≪≫
        (DerivedCategory.singleFunctor CM d).mapIso eB ≪≫
        ((Q.mapDerivedCategorySingleFunctor d).app BK).symm).hom) ≫
      Q.mapDerivedCategory.map
        (((DerivedCategory.singleFunctor CK d).mapIso cK ≪≫
          ((FK.mapDerivedCategorySingleFunctor d).app M).symm).hom) := by
  exact singleComparison_square
    (DerivedCategory.singleFunctor CL d) (DerivedCategory.singleFunctor CK d)
    (DerivedCategory.singleFunctor CM d) R Q R.mapDerivedCategory Q.mapDerivedCategory
    (R.mapDerivedCategorySingleFunctor d) (Q.mapDerivedCategorySingleFunctor d)
    cL cK ((FL.mapDerivedCategorySingleFunctor d).app M)
    ((FK.mapDerivedCategorySingleFunctor d).app M)
    ((FL.mapDerivedCategorySingleFunctor d).hom.app M)
    ((FK.mapDerivedCategorySingleFunctor d).inv.app M) rfl rfl
    eB (eA.app M) _ _ _ _ rfl rfl rfl
    (Langlands.Cohomology.exactDerivedSquareIso_hom_app_single FL FK R Q eA M d) h

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

-- The equation lemma `eq_1` of the derived source change states that it is the composite of
-- the restriction comparison, the single-degree image of the ordinary restricted source change
-- and the inverse of the reindexing comparison. Declaring it a local simp lemma generates it in
-- this module.
attribute [local simp]
  Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedChangeIso.eq_1
