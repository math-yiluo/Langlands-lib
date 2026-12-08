import Langlands.Geometry.EtaleDerivedPullbackFunctoriality
import Langlands.Geometry.EtaleGeometricCoefficientPullback
import Langlands.Geometry.EtaleProductRingProjection

/-! # Étale restriction and projection to a coefficient factor -/

noncomputable section

namespace Langlands.Geometry.EtaleProductRingProjection

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage EtalePullback
open Langlands.Cohomology
open Langlands.LinearAlgebra.ModuleProductRingProjection

universe u wXA wYA wXB wYB wA wB

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {ι : Type u} [DecidableEq ι] (R : ι → Type u) [∀ i, CommRing (R i)] (j : ι)
variable {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f]

local notation "A" => (∀ i, R i)
local notation "B" => R j
local notation "ev" => Pi.evalRingHom R j
local notation "Ext" => ModuleCat.extendScalars ev
local notation "Coext" => ModuleCat.coextendScalars ev
local notation "C[" Z "]" => sheafCoextendScalars ev Z
local notation "E[" Z "]" => sheafExtendScalars ev Z
local notation "restrictionA" => restriction f (ModuleCat A)
local notation "restrictionB" => restriction f (ModuleCat B)

/-- Étale restriction commutes with projection to a coefficient factor.
Coextension of the section modules commutes with the precomposition
defining étale restriction. -/
def restrictionFactorProjectionIso :
    E[X] ⋙ restrictionB ≅ restrictionA ⋙ E[Y] :=
  isoWhiskerRight (sheafExtendScalarsIsoCoextendScalars R j X) restrictionB ≪≫
    (Iso.refl (C[X] ⋙ restrictionB)) ≪≫
    isoWhiskerLeft restrictionA (sheafExtendScalarsIsoCoextendScalars R j Y).symm

/-- Express the restriction comparison in terms of actual scheme inverse images. -/
def inverseImageFactorProjectionIso :
    E[X] ⋙ inverseImage f B ≅ inverseImage f A ⋙ E[Y] :=
  isoWhiskerLeft E[X] (inverseImageIsoRestriction f B) ≪≫
    restrictionFactorProjectionIso R j f ≪≫
    isoWhiskerRight (inverseImageIsoRestriction f A).symm E[Y]

omit [DecidableEq ι] in
/-- The pointwise coextension comparison on sections respects the
section restriction induced by an étale map. -/
theorem sectionsCoextendScalarsIso_sectionsMap (F : ModuleSheaf X A) :
    (Coext).map ((sectionsMap f A).app F) ≫
        (sectionsCoextendScalarsIso R j Y).hom.app ((restrictionA).obj F) =
      (sectionsCoextendScalarsIso R j X).hom.app F ≫
        (sectionsMap f B).app (C[X].obj F) := by
  dsimp only [sectionsMap, sectionsCoextendScalarsIso]
  simp only [Iso.trans_hom, Iso.symm_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp, Category.assoc]
  rw [← (Coext).map_comp_assoc ((sectionsIso Y A).inv.app ((restrictionA).obj F))
    ((sectionsIso Y A).hom.app ((restrictionA).obj F)), Iso.inv_hom_id_app,
    (Coext).map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
  rfl

/-- The comparison on global sections commutes with étale restriction
under the canonical coefficient-factor comparison. -/
theorem sectionsFactorProjectionIso_sectionsMap (F : ModuleSheaf X A) :
    (Ext).map ((sectionsMap f A).app F) ≫
        (sectionsFactorProjectionIso R j Y).hom.app ((restrictionA).obj F) =
      (sectionsFactorProjectionIso R j X).hom.app F ≫
        (sectionsMap f B).app (E[X].obj F) ≫
          (sections Y B).map ((restrictionFactorProjectionIso R j f).hom.app F) := by
  let e := sheafExtendScalarsIsoCoextendScalars R j
  have h₁ := (extendScalarsIsoCoextendScalars R j).hom.naturality ((sectionsMap f A).app F)
  have h₂ := (sectionsMap f B).naturality ((e X).inv.app F)
  simp only [sectionsFactorProjectionIso, restrictionFactorProjectionIso, Iso.trans_hom,
    Iso.symm_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj,
    Iso.refl_hom, Category.id_comp, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% (sectionsCoextendScalarsIso_sectionsMap R j f F)]
  simp only [Functor.comp_map] at h₂
  rw [reassoc_of% h₂]
  rw [← (sections Y B).map_comp_assoc ((restrictionB).map ((e X).inv.app F))
    ((restrictionB).map ((e X).hom.app F)), ← (restrictionB).map_comp,
    Iso.inv_hom_id_app, (restrictionB).map_id, (sections Y B).map_id, Category.id_comp]

section Derived

local instance moduleCoextend_isLeftAdjoint :
    (ModuleCat.coextendScalars.{u, u, u} ev).IsLeftAdjoint :=
  ((ModuleCat.extendRestrictScalarsAdj ev).ofNatIsoLeft
    (extendScalarsIsoCoextendScalars R j)).isLeftAdjoint

local instance sheafCoextend_isLeftAdjoint (Z : Scheme.{u}) : C[Z].IsLeftAdjoint :=
  (sheafCoextendRestrictScalarsAdj R j Z).isLeftAdjoint

local instance moduleCoextend_additive : (ModuleCat.coextendScalars.{u, u, u} ev).Additive :=
  (ModuleCat.restrictCoextendScalarsAdj ev).right_adjoint_additive

local instance sheafRestrict_additive (Z : Scheme.{u}) : (sheafRestrictScalars ev Z).Additive where
  map_add := by
    intros
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    rfl

local instance sheafCoextend_additive (Z : Scheme.{u}) : C[Z].Additive :=
  (sheafRestrictCoextendScalarsAdj ev Z).right_adjoint_additive

private def cohomologyCoextendIso (Z : Scheme.{u}) (n : ℕ) :
    cohomology Z A n ⋙ Coext ≅ C[Z] ⋙ cohomology Z B n :=
  DerivedComparison.rightDerivedCompIso (sections Z A) Coext C[Z] (sections Z B)
    (sectionsCoextendScalarsIso R j Z) n

private theorem cohomologyCoextendIso_app_ofResolution (Z : Scheme.{u})
    {F : ModuleSheaf Z A} (I : InjectiveResolution F) (n : ℕ) :
    (cohomologyCoextendIso R j Z n).hom.app F =
      (DerivedComparison.compIsoOfResolution (sections Z A) Coext C[Z] (sections Z B)
        (sectionsCoextendScalarsIso R j Z) I n).hom := by
  have h := DerivedComparison.compIsoOfResolution_naturality (sections Z A) Coext C[Z] (sections Z B)
    (sectionsCoextendScalarsIso R j Z) (𝟙 F) (injectiveResolution F) I
    (InjectiveResolution.desc (𝟙 F) I (injectiveResolution F))
    (InjectiveResolution.desc_commutes_zero (𝟙 F) I (injectiveResolution F)) n
  simpa [cohomologyCoextendIso, DerivedComparison.rightDerivedCompIso] using h.symm

private theorem cohomologyCoextendIso_cohomologyMap (F : ModuleSheaf X A) (n : ℕ) :
    (Coext).map ((cohomologyMap f A n).app F) ≫
        (cohomologyCoextendIso R j Y n).hom.app ((restrictionA).obj F) =
      (cohomologyCoextendIso R j X n).hom.app F ≫
        (cohomologyMap f B n).app (C[X].obj F) := by
  let I := injectiveResolution F
  let J := restrictedResolution f A I
  let I' := DerivedComparison.mapInjectiveResolution C[X] I
  let J' := DerivedComparison.mapInjectiveResolution C[Y] J
  let J'' := restrictedResolution f B I'
  have haug : (J'').ι.f 0 = (J').ι.f 0 := by
    change (DerivedComparison.mapInjectiveResolution restrictionB I').ι.f 0 =
      (DerivedComparison.mapInjectiveResolution C[Y] J).ι.f 0
    rw [DerivedComparison.mapInjectiveResolution_ι_f_zero restrictionB I',
      DerivedComparison.mapInjectiveResolution_ι_f_zero C[Y] J]
    change (restrictionB).map ((DerivedComparison.mapInjectiveResolution C[X] I).ι.f 0) =
      C[Y].map ((DerivedComparison.mapInjectiveResolution restrictionA I).ι.f 0)
    rw [DerivedComparison.mapInjectiveResolution_ι_f_zero C[X] I,
      DerivedComparison.mapInjectiveResolution_ι_f_zero restrictionA I]
    rfl
  have hJ : (J''.isoRightDerivedObj (sections Y B) n).inv =
      (J'.isoRightDerivedObj (sections Y B) n).inv := by
    have h := InjectiveResolution.isoRightDerivedObj_inv_naturality (𝟙 _) J'' J'
      (𝟙 _) (by simp only [Category.comp_id, Category.id_comp, HomologicalComplex.id_f, haug])
        (sections Y B) n
    simpa using h
  have hcomplex :
      ((Coext).mapHomologicalComplex _).map (resolutionSectionsMap f A I) ≫
        (DerivedComparison.complexIso (sections Y A) Coext C[Y] (sections Y B)
          (sectionsCoextendScalarsIso R j Y) J.cocomplex).hom =
      (DerivedComparison.complexIso (sections X A) Coext C[X] (sections X B)
          (sectionsCoextendScalarsIso R j X) I.cocomplex).hom ≫ resolutionSectionsMap f B I' := by
    apply HomologicalComplex.hom_ext
    intro i
    exact sectionsCoextendScalarsIso_sectionsMap R j f (I.cocomplex.X i)
  rw [cohomologyCoextendIso_app_ofResolution R j X I n,
    cohomologyCoextendIso_app_ofResolution R j Y J n,
    cohomologyMap_app_ofResolution f A I n, cohomologyMap_app_ofResolution f B I' n, hJ]
  simp only [DerivedComparison.compIsoOfResolution, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  have hn := DerivedComparison.mapHomologyIso_inv_naturality Coext (resolutionSectionsMap f A I) n
  rw [← (Coext).map_comp_assoc ((J.isoRightDerivedObj (sections Y A) n).inv)
    ((J.isoRightDerivedObj (sections Y A) n).hom), Iso.inv_hom_id, (Coext).map_id, Category.id_comp,
    reassoc_of% hn,
    ← Functor.map_comp_assoc, hcomplex, Functor.map_comp]
  simp only [I', Iso.inv_hom_id_assoc, Category.assoc]
  rfl

/-- In every ordinary cohomology degree, projection to a coefficient factor
intertwines pullback along an étale map. -/
theorem cohomologyFactorProjectionIso_cohomologyMap (F : ModuleSheaf X A) (n : ℕ) :
    (Ext).map ((cohomologyMap f A n).app F) ≫
        (cohomologyFactorProjectionIso R j Y n).hom.app ((restrictionA).obj F) =
      (cohomologyFactorProjectionIso R j X n).hom.app F ≫
        (cohomologyMap f B n).app (E[X].obj F) ≫
          (cohomology Y B n).map ((restrictionFactorProjectionIso R j f).hom.app F) := by
  let e := sheafExtendScalarsIsoCoextendScalars R j
  have he (Z : Scheme.{u}) : cohomologyFactorProjectionIso R j Z n =
      isoWhiskerLeft (cohomology Z A n) (extendScalarsIsoCoextendScalars R j) ≪≫
        cohomologyCoextendIso R j Z n ≪≫ isoWhiskerRight (e Z).symm (cohomology Z B n) := rfl
  have h₁ := (extendScalarsIsoCoextendScalars R j).hom.naturality ((cohomologyMap f A n).app F)
  have h₂ := (cohomologyMap f B n).naturality ((e X).inv.app F)
  simp only [he, restrictionFactorProjectionIso, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj,
    Iso.refl_hom, Category.id_comp, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% (cohomologyCoextendIso_cohomologyMap R j f F n)]
  simp only [Functor.comp_map] at h₂
  rw [reassoc_of% h₂]
  rw [← (cohomology Y B n).map_comp_assoc ((restrictionB).map ((e X).inv.app F))
    ((restrictionB).map ((e X).hom.app F)), ← (restrictionB).map_comp,
    Iso.inv_hom_id_app, (restrictionB).map_id, (cohomology Y B n).map_id, Category.id_comp]

/-- Projection intertwines the pullback with a coefficient map on the
restricted sheaf. -/
theorem cohomologyFactorProjectionIso_cohomologyMapWithCoefficients
    {F : ModuleSheaf X A} {G : ModuleSheaf Y A} (α : (restrictionA).obj F ⟶ G) (n : ℕ) :
    (Ext).map (cohomologyMapWithCoefficients f A n α) ≫
        (cohomologyFactorProjectionIso R j Y n).hom.app G =
      (cohomologyFactorProjectionIso R j X n).hom.app F ≫
        cohomologyMapWithCoefficients f B n
          ((restrictionFactorProjectionIso R j f).hom.app F ≫ E[Y].map α) := by
  have h := (cohomologyFactorProjectionIso R j Y n).hom.naturality α
  simp only [Functor.comp_map] at h
  simp only [cohomologyMapWithCoefficients, Functor.map_comp, Category.assoc]
  rw [h, reassoc_of% (cohomologyFactorProjectionIso_cohomologyMap R j f F n)]

end Derived

open EtaleDerivedGlobalPullback

variable [HasDerivedCategory.{wXA} (ModuleSheaf X (∀ i, R i))]
variable [HasDerivedCategory.{wYA} (ModuleSheaf Y (∀ i, R i))]
variable [HasDerivedCategory.{wXB} (ModuleSheaf X (R j))] [HasDerivedCategory.{wYB} (ModuleSheaf Y (R j))]
variable [HasDerivedCategory.{wA} (ModuleCat.{u} (∀ i, R i))]
variable [HasDerivedCategory.{wB} (ModuleCat.{u} (R j))]

/-- In the geometric inverse-image normalization, the factor comparison
intertwines pullback followed by any coefficient transition. -/
theorem cohomologyFactorProjectionIso_cohomologyPullbackWithCoefficients
    {F : ModuleSheaf X A} {G : ModuleSheaf Y A} (α : (inverseImage f A).obj F ⟶ G) (n : ℕ) :
    (Ext).map (cohomologyPullbackWithCoefficients f A n α) ≫
        (cohomologyFactorProjectionIso R j Y n).hom.app G =
      (cohomologyFactorProjectionIso R j X n).hom.app F ≫
        cohomologyPullbackWithCoefficients f B n
          ((inverseImageFactorProjectionIso R j f).hom.app F ≫ E[Y].map α) := by
  let α' := (inverseImageIsoRestriction f A).inv.app F ≫ α
  have hA := cohomologyPullbackWithCoefficients_restriction f A n α'
  simp only [α', Iso.hom_inv_id_app_assoc] at hA
  have hβ : (inverseImageFactorProjectionIso R j f).hom.app F ≫ E[Y].map α =
      (inverseImageIsoRestriction f B).hom.app (E[X].obj F) ≫
        ((restrictionFactorProjectionIso R j f).hom.app F ≫ E[Y].map α') := by
    simp only [inverseImageFactorProjectionIso, α', Iso.trans_hom, Iso.symm_hom,
      isoWhiskerLeft_hom, isoWhiskerRight_hom, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp, Category.assoc]
  rw [hA, cohomologyFactorProjectionIso_cohomologyMapWithCoefficients, hβ,
    cohomologyPullbackWithCoefficients_restriction]

end Langlands.Geometry.EtaleProductRingProjection
