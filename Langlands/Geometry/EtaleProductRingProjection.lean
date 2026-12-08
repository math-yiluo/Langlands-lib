import Langlands.Cohomology.DerivedComparison
import Langlands.Geometry.EtaleInverseImageRestrictScalars
import Langlands.LinearAlgebra.ModuleProductRingProjection

/-! # Projection of étale cohomology to a coefficient factor -/

noncomputable section

namespace Langlands.Geometry.EtaleProductRingProjection

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage
open Langlands.LinearAlgebra.ModuleProductRingProjection

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {ι : Type u} [DecidableEq ι] (R : ι → Type u) [∀ i, CommRing (R i)] (j : ι)

set_option quotPrecheck false in
local notation "A" => (∀ i, R i)
local notation "B" => R j
local notation "ev" => Pi.evalRingHom R j
local notation "Ext" => ModuleCat.extendScalars ev
local notation "Coext" => ModuleCat.coextendScalars ev

private def moduleCoextendRestrictScalarsAdj :
    Coext ⊣ ModuleCat.restrictScalars.{u} ev :=
  (ModuleCat.extendRestrictScalarsAdj ev).ofNatIsoLeft (extendScalarsIsoCoextendScalars R j)

/-- The left adjunction of coextension and restriction on modules descends to
sheaves on the small étale site of a scheme. -/
def sheafCoextendRestrictScalarsAdj (X : Scheme.{u}) :
    sheafCoextendScalars ev X ⊣ sheafRestrictScalars ev X :=
  ((moduleCoextendRestrictScalarsAdj R j).whiskerRight X.Etaleᵒᵖ).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} A))
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} B))
    (Iso.refl _) (Iso.refl _)

/-- Sheafified tensor extension along a factor projection agrees with
coextension on each section module. -/
def sheafExtendScalarsIsoCoextendScalars (X : Scheme.{u}) :
    sheafExtendScalars ev X ≅ sheafCoextendScalars ev X :=
  (sheafExtendRestrictScalarsAdj ev X).leftAdjointUniq (sheafCoextendRestrictScalarsAdj R j X)

/-- Global sections commute with coextension along the factor projection. -/
def sectionsCoextendScalarsIso (X : Scheme.{u}) :
    sections X A ⋙ Coext ≅ sheafCoextendScalars ev X ⋙ sections X B :=
  isoWhiskerRight (sectionsIso X A) Coext ≪≫
    isoWhiskerLeft (sheafCoextendScalars ev X) (sectionsIso X B).symm

/-- Sections, in particular on a geometric point, commute with projection
to a coefficient factor. -/
def sectionsFactorProjectionIso (X : Scheme.{u}) :
    sections X A ⋙ Ext ≅ sheafExtendScalars ev X ⋙ sections X B :=
  isoWhiskerLeft (sections X A) (extendScalarsIsoCoextendScalars R j) ≪≫
    sectionsCoextendScalarsIso R j X ≪≫
    isoWhiskerRight (sheafExtendScalarsIsoCoextendScalars R j X).symm (sections X B)

/-- On a product of coefficient rings, projection to a factor commutes with
all small-étale cohomology functors. -/
def cohomologyFactorProjectionIso (X : Scheme.{u}) (n : ℕ) :
    cohomology X A n ⋙ Ext ≅ sheafExtendScalars ev X ⋙ cohomology X B n := by
  letI : (Coext).IsLeftAdjoint := (moduleCoextendRestrictScalarsAdj R j).isLeftAdjoint
  letI : (sheafCoextendScalars ev X).IsLeftAdjoint :=
    (sheafCoextendRestrictScalarsAdj R j X).isLeftAdjoint
  letI : (Coext).Additive := (ModuleCat.restrictCoextendScalarsAdj ev).right_adjoint_additive
  letI : (sheafRestrictScalars ev X).Additive :=
    { map_add := by
        intros
        apply CategoryTheory.Sheaf.hom_ext
        apply NatTrans.ext
        funext U
        rfl }
  letI : (sheafCoextendScalars ev X).Additive :=
    (sheafRestrictCoextendScalarsAdj ev X).right_adjoint_additive
  exact isoWhiskerLeft (cohomology X A n) (extendScalarsIsoCoextendScalars R j) ≪≫
    Langlands.Cohomology.DerivedComparison.rightDerivedCompIso
      (sections X A) Coext (sheafCoextendScalars ev X) (sections X B)
      (sectionsCoextendScalarsIso R j X) n ≪≫
    isoWhiskerRight (sheafExtendScalarsIsoCoextendScalars R j X).symm (cohomology X B n)

/-- Projection to a coefficient factor commutes with the inverse limit of a
diagram of étale cohomology modules. -/
def cohomologyFactorLimitIso {J : Type u} [Category.{u} J] (X : Scheme.{u})
    (L : J ⥤ ModuleSheaf X A) (n : ℕ) :
    (Ext).obj (limit (L ⋙ cohomology X A n)) ≅
      limit ((L ⋙ sheafExtendScalars ev X) ⋙ cohomology X B n) := by
  letI : (Ext).IsRightAdjoint := (restrictScalarsAdjExtendScalars R j).isRightAdjoint
  exact preservesLimitIso Ext (L ⋙ cohomology X A n) ≪≫
    HasLimit.isoOfNatIso
      (Functor.associator L (cohomology X A n) Ext ≪≫
        isoWhiskerLeft L (cohomologyFactorProjectionIso R j X n) ≪≫
        (Functor.associator L (sheafExtendScalars ev X) (cohomology X B n)).symm)

/-- On every projection of the limit, the comparison applies the cohomology
comparison for that coefficient stage. -/
@[reassoc]
theorem cohomologyFactorLimitIso_hom_π {J : Type u} [Category.{u} J] (X : Scheme.{u})
    (L : J ⥤ ModuleSheaf X A) (n : ℕ) (i : J) :
    (cohomologyFactorLimitIso R j X L n).hom ≫
        limit.π ((L ⋙ sheafExtendScalars ev X) ⋙ cohomology X B n) i =
      (Ext).map (limit.π (L ⋙ cohomology X A n) i) ≫
        (cohomologyFactorProjectionIso R j X n).hom.app (L.obj i) := by
  simp only [cohomologyFactorLimitIso, Iso.trans_hom, NatTrans.comp_app,
    HasLimit.isoOfNatIso_hom_π, Category.assoc, preservesLimitIso_hom_π_assoc,
    Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
    Category.id_comp, Category.comp_id, isoWhiskerLeft_hom, Functor.whiskerLeft_app]

end Langlands.Geometry.EtaleProductRingProjection
