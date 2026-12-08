import Langlands.Geometry.EtaleProductRingProjectionPullback
import Langlands.Geometry.EtaleTorsorStageTrace

/-! # Projection to a coefficient factor and the trace of an étale torsor -/

noncomputable section

namespace Langlands.Geometry.EtaleProductRingProjection

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage EtalePullback EtaleTorsorTrace
open Langlands.Cohomology Langlands.Shimura.Coefficients
open Langlands.LinearAlgebra.ModuleProductRingProjection

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {ι : Type u} [DecidableEq ι] (R : ι → Type u) [∀ i, CommRing (R i)] (j : ι)
variable {X : Scheme.{u}} {Γ : Type u} [Group Γ] [Fintype Γ]
variable (P : Action X.Etale Γ) (hP : IsFiniteGeometricTorsor X P)

local notation "A" => (∀ i, R i)
local notation "B" => R j
local notation "ev" => Pi.evalRingHom R j
local notation "Ext" => ModuleCat.extendScalars ev
local notation "Coext" => ModuleCat.coextendScalars ev
local notation "C[" Z "]" => sheafCoextendScalars ev Z
local notation "E[" Z "]" => sheafExtendScalars ev Z
local notation "Y" => P.V.left
local notation "p" => proj P
local notation "restrictionA" => restriction p (ModuleCat A)
local notation "restrictionB" => restriction p (ModuleCat B)

omit [DecidableEq ι] in
private theorem coextend_traceNat (F : ModuleSheaf X A) :
    (Coext).map ((traceNat P A hP).app F) = (traceNat P B hP).app (C[X].obj F) := by
  let G := galoisCovering P hP
  let F' := C[X].obj F
  ext t b
  apply G.map_p_injective F
  have h := G.restrict_traceSections F' t
  let eval : (Coext).obj (F.obj.obj (op P.V)) →+ F.obj.obj (op P.V) :=
    { toFun := fun z => z b
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hb := congrArg eval h
  rw [_root_.map_sum] at hb
  change F.obj.map G.p.op (G.traceSections F (t b)) =
    F.obj.map G.p.op
      (ModuleCat.CoextendScalars.equiv ev (F.obj.obj (op (⊤_ X.Etale))) (G.traceSections F' t) b)
  rw [G.restrict_traceSections F]
  exact hb.symm

omit [DecidableEq ι] in
private theorem sectionsCoextendScalarsIso_sectionTrace (F : ModuleSheaf X A) :
    (Coext).map ((sectionTrace P A hP).app F) ≫
        (sectionsCoextendScalarsIso R j X).hom.app F =
      (sectionsCoextendScalarsIso R j Y).hom.app ((restrictionA).obj F) ≫
        (sectionTrace P B hP).app (C[X].obj F) := by
  dsimp only [sectionTrace, sectionsCoextendScalarsIso]
  simp only [Iso.trans_hom, Iso.symm_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp, Category.assoc]
  rw [← (Coext).map_comp_assoc ((sectionsIso X A).inv.app F) ((sectionsIso X A).hom.app F),
    Iso.inv_hom_id_app, (Coext).map_id, Category.id_comp]
  have hcancel :
      (sectionsIso Y B).inv.app (C[Y].obj ((restrictionA).obj F)) ≫
        (sectionsIso Y B).hom.app ((restrictionB).obj (C[X].obj F)) = 𝟙 _ :=
    Iso.inv_hom_id_app (sectionsIso Y B) ((restrictionB).obj (C[X].obj F))
  rw [reassoc_of% hcancel, coextend_traceNat R j P hP F]
  rfl

local instance traceModuleCoextend_isLeftAdjoint :
    (ModuleCat.coextendScalars.{u, u, u} ev).IsLeftAdjoint :=
  ((ModuleCat.extendRestrictScalarsAdj ev).ofNatIsoLeft
    (extendScalarsIsoCoextendScalars R j)).isLeftAdjoint

local instance traceSheafCoextend_isLeftAdjoint (Z : Scheme.{u}) : C[Z].IsLeftAdjoint :=
  (sheafCoextendRestrictScalarsAdj R j Z).isLeftAdjoint

local instance traceModuleCoextend_additive : (ModuleCat.coextendScalars.{u, u, u} ev).Additive :=
  (ModuleCat.restrictCoextendScalarsAdj ev).right_adjoint_additive

local instance traceSheafRestrict_additive (Z : Scheme.{u}) : (sheafRestrictScalars ev Z).Additive where
  map_add := by
    intros
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    rfl

local instance traceSheafCoextend_additive (Z : Scheme.{u}) : C[Z].Additive :=
  (sheafRestrictCoextendScalarsAdj ev Z).right_adjoint_additive

/-- The cohomology comparison for projection expressed using coextension on
section modules and on sheaves. -/
def cohomologyCoefficientCoextensionIso (Z : Scheme.{u}) (n : ℕ) :
    cohomology Z A n ⋙ Coext ≅ C[Z] ⋙ cohomology Z B n :=
  DerivedComparison.rightDerivedCompIso (sections Z A) Coext C[Z] (sections Z B)
    (sectionsCoextendScalarsIso R j Z) n

private theorem cohomologyCoefficientCoextensionIso_app_ofResolution (Z : Scheme.{u})
    {F : ModuleSheaf Z A} (I : InjectiveResolution F) (n : ℕ) :
    (cohomologyCoefficientCoextensionIso R j Z n).hom.app F =
      (DerivedComparison.compIsoOfResolution (sections Z A) Coext C[Z] (sections Z B)
        (sectionsCoextendScalarsIso R j Z) I n).hom := by
  have h := DerivedComparison.compIsoOfResolution_naturality (sections Z A) Coext C[Z] (sections Z B)
    (sectionsCoextendScalarsIso R j Z) (𝟙 F) (injectiveResolution F) I
    (InjectiveResolution.desc (𝟙 F) I (injectiveResolution F))
    (InjectiveResolution.desc_commutes_zero (𝟙 F) I (injectiveResolution F)) n
  simpa [cohomologyCoefficientCoextensionIso, DerivedComparison.rightDerivedCompIso] using h.symm

private theorem cohomologyCoefficientCoextensionIso_cohomologyTrace (F : ModuleSheaf X A) (n : ℕ) :
    (Coext).map ((cohomologyTrace P A hP n).app F) ≫
        (cohomologyCoefficientCoextensionIso R j X n).hom.app F =
      (cohomologyCoefficientCoextensionIso R j Y n).hom.app ((restrictionA).obj F) ≫
        (cohomologyTrace P B hP n).app (C[X].obj F) := by
  let I := injectiveResolution F
  let J := restrictedResolution p A I
  let I' := DerivedComparison.mapInjectiveResolution C[X] I
  let J' := DerivedComparison.mapInjectiveResolution C[Y] J
  let J'' := restrictedResolution p B I'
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
  have hJinv : (J''.isoRightDerivedObj (sections Y B) n).inv =
      (J'.isoRightDerivedObj (sections Y B) n).inv := by
    have h := InjectiveResolution.isoRightDerivedObj_inv_naturality (𝟙 _) J'' J'
      (𝟙 _) (by simp only [Category.comp_id, Category.id_comp, HomologicalComplex.id_f, haug])
        (sections Y B) n
    simpa using h
  have hJ : (J''.isoRightDerivedObj (sections Y B) n).hom =
      (J'.isoRightDerivedObj (sections Y B) n).hom := by
    rw [← cancel_mono (J'.isoRightDerivedObj (sections Y B) n).inv, ← hJinv,
      Iso.hom_inv_id, hJinv, Iso.hom_inv_id]
  let tr := (NatTrans.mapHomologicalComplex (sectionTrace P A hP) _).app I.cocomplex
  let tr' := (NatTrans.mapHomologicalComplex (sectionTrace P B hP) _).app I'.cocomplex
  have hcomplex :
      ((Coext).mapHomologicalComplex _).map tr ≫
        (DerivedComparison.complexIso (sections X A) Coext C[X] (sections X B)
          (sectionsCoextendScalarsIso R j X) I.cocomplex).hom =
      (DerivedComparison.complexIso (sections Y A) Coext C[Y] (sections Y B)
          (sectionsCoextendScalarsIso R j Y) J.cocomplex).hom ≫ tr' := by
    apply HomologicalComplex.hom_ext
    intro i
    exact sectionsCoextendScalarsIso_sectionTrace R j P hP (I.cocomplex.X i)
  rw [cohomologyCoefficientCoextensionIso_app_ofResolution R j X I n,
    cohomologyCoefficientCoextensionIso_app_ofResolution R j Y J n,
    cohomologyTrace_app_ofResolution P A hP I n, cohomologyTrace_app_ofResolution P B hP I' n]
  change _ = _ ≫ (J''.isoRightDerivedObj (sections Y B) n).hom ≫ _ ≫ _
  rw [hJ]
  simp only [DerivedComparison.compIsoOfResolution, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  have hn := DerivedComparison.mapHomologyIso_inv_naturality Coext tr n
  rw [← (Coext).map_comp_assoc ((I.isoRightDerivedObj (sections X A) n).inv)
    ((I.isoRightDerivedObj (sections X A) n).hom), Iso.inv_hom_id, (Coext).map_id, Category.id_comp,
    reassoc_of% hn, ← Functor.map_comp_assoc, hcomplex, Functor.map_comp]
  simp only [J', Iso.inv_hom_id_assoc, Category.assoc]
  rfl

/-- Projection to a coefficient factor commutes with the trace on étale cohomology. -/
theorem cohomologyFactorProjectionIso_cohomologyTrace (F : ModuleSheaf X A) (n : ℕ) :
    (Ext).map ((cohomologyTrace P A hP n).app F) ≫
        (cohomologyFactorProjectionIso R j X n).hom.app F =
      (cohomologyFactorProjectionIso R j Y n).hom.app ((restrictionA).obj F) ≫
        (cohomology Y B n).map ((restrictionFactorProjectionIso R j p).inv.app F) ≫
          (cohomologyTrace P B hP n).app (E[X].obj F) := by
  let e := sheafExtendScalarsIsoCoextendScalars R j
  have he (Z : Scheme.{u}) : cohomologyFactorProjectionIso R j Z n =
      isoWhiskerLeft (cohomology Z A n) (extendScalarsIsoCoextendScalars R j) ≪≫
        cohomologyCoefficientCoextensionIso R j Z n ≪≫
          isoWhiskerRight (e Z).symm (cohomology Z B n) := rfl
  have h₁ := (extendScalarsIsoCoextendScalars R j).hom.naturality ((cohomologyTrace P A hP n).app F)
  have h₂ := (cohomologyTrace P B hP n).naturality ((e X).inv.app F)
  simp only [he, restrictionFactorProjectionIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, isoWhiskerLeft_hom, isoWhiskerRight_hom, isoWhiskerLeft_inv,
    isoWhiskerRight_inv, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Iso.refl_inv, Category.id_comp, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% (cohomologyCoefficientCoextensionIso_cohomologyTrace R j P hP F n)]
  simp only [Functor.comp_map] at h₂
  rw [← h₂, ← (cohomology Y B n).map_comp_assoc, Iso.inv_hom_id_app,
    (cohomology Y B n).map_id, Category.id_comp]

/-- The trace square expressed on scheme inverse images. -/
theorem cohomologyFactorProjectionIso_inverseImageTrace (F : ModuleSheaf X A) (n : ℕ) :
    (Ext).map ((inverseImageTrace P A hP n).app F) ≫
        (cohomologyFactorProjectionIso R j X n).hom.app F =
      (cohomologyFactorProjectionIso R j Y n).hom.app ((inverseImage p A).obj F) ≫
        (cohomology Y B n).map ((inverseImageFactorProjectionIso R j p).inv.app F) ≫
          (inverseImageTrace P B hP n).app (E[X].obj F) := by
  have h := (cohomologyFactorProjectionIso R j Y n).hom.naturality
    ((inverseImageIsoRestriction p A).hom.app F)
  simp only [Functor.comp_map] at h
  rw [inverseImageTrace_app, Functor.map_comp, Category.assoc,
    cohomologyFactorProjectionIso_cohomologyTrace, reassoc_of% h, inverseImageTrace_app]
  simp only [inverseImageFactorProjectionIso, Iso.trans_inv, Iso.symm_inv, isoWhiskerRight_inv,
    isoWhiskerLeft_inv, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.map_comp, Category.assoc]
  rw [← (cohomology Y B n).map_comp_assoc
      ((inverseImageIsoRestriction p B).inv.app (E[X].obj F))
      ((inverseImageIsoRestriction p B).hom.app (E[X].obj F)),
    Iso.inv_hom_id_app, (cohomology Y B n).map_id, Category.id_comp]

/-- The trace square including a reverse coefficient transition on the total scheme. -/
theorem cohomologyFactorProjectionIso_stageTrace (F : ModuleSheaf X A) (n : ℕ)
    {L : ModuleSheaf Y A} (δ : L ⟶ (inverseImage p A).obj F) :
    (Ext).map (stageTrace P A hP n rfl F δ) ≫
        (cohomologyFactorProjectionIso R j X n).hom.app F =
      (cohomologyFactorProjectionIso R j Y n).hom.app L ≫
        stageTrace P B hP n rfl (E[X].obj F)
          (E[Y].map δ ≫ (inverseImageFactorProjectionIso R j p).inv.app F) := by
  have h := (cohomologyFactorProjectionIso R j Y n).hom.naturality δ
  simp only [Functor.comp_map] at h
  simp only [stageTrace, inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id, Functor.map_comp, Category.assoc]
  rw [cohomologyFactorProjectionIso_inverseImageTrace, reassoc_of% h]

end Langlands.Geometry.EtaleProductRingProjection
