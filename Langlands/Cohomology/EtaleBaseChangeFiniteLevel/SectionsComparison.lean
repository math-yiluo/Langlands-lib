import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.LiftedInverseImage
import Langlands.Geometry.EtaleInverseImageRestrictionCoherence
import Langlands.Geometry.EtaleInverseImageConstant
import Langlands.Geometry.EtaleGeometricCoefficientPullback
import WeilConjectures.AlgebraicGeometry.Sites.UpperStarSections

noncomputable section

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleDerivedGlobalPullback
open Langlands.Shimura.Coefficients

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

variable (R : Type u) [CommRing R]

private abbrev identityEtale (X : Scheme.{u}) : X.Etale := Scheme.Etale.mk (𝟙 X)

private def identityEtaleIsTerminal (X : Scheme.{u}) : IsTerminal (identityEtale X) :=
  MorphismProperty.Over.mkIdTerminal (@Etale) X

/-- The identification of global sections with evaluation at the identity étale object. -/
def sectionsAtIdentity (X : Scheme.{u}) :
    sections X R ≅ (sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op (identityEtale X)) :=
  sectionsIso X R ≪≫ (sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).mapIso
    ((identityEtaleIsTerminal X).uniqueUpToIso terminalIsTerminal).op

private abbrev identityToPullback {X Z : Scheme.{u}} (p : Z ⟶ X) :
    identityEtale Z ⟶ (etaleObjectPullback p).obj (identityEtale X) :=
  Etale.homToPullback p p (by simp)

private lemma sectionsPullbackWithCoefficients_atIdentity
    {X Z : Scheme.{u}} (p : Z ⟶ X) {F : ModuleSheaf X R} {G : ModuleSheaf Z R}
    (α : (inverseImage p R).obj F ⟶ G) :
    sectionsPullbackWithCoefficients p R α ≫ (sectionsAtIdentity R Z).hom.app G =
      (sectionsAtIdentity R X).hom.app F ≫
        ((inverseImageAdjunction p R).homEquiv _ _ α).hom.app (op (identityEtale X)) ≫
        G.obj.map (identityToPullback p).op := by
  let β := (inverseImageAdjunction p R).homEquiv F G α
  have hn := (EtaleDerivedDirectImage.directImageSectionsIso p R).hom.naturality α
  change (sections X R).map ((EtaleDirectImage.directImage p (ModuleCat.{u} R)).map α) ≫
    (EtaleDerivedDirectImage.directImageSectionsIso p R).hom.app G =
    (EtaleDerivedDirectImage.directImageSectionsIso p R).hom.app _ ≫ (sections Z R).map α at hn
  rw [sectionsPullbackWithCoefficients, sectionsPullback_app_eq]
  simp only [Category.assoc]
  erw [← reassoc_of% hn, ← Functor.map_comp_assoc]
  change (sections X R).map β ≫ _ = _
  have he := (sectionsIso X R).hom.naturality β
  simp only [sectionsAtIdentity, EtaleDerivedDirectImage.directImageSectionsIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% he]
  let iX := (identityEtaleIsTerminal X).uniqueUpToIso (terminalIsTerminal (C := X.Etale))
  let iZ := (identityEtaleIsTerminal Z).uniqueUpToIso (terminalIsTerminal (C := Z.Etale))
  let d := PreservesTerminal.iso (etaleObjectPullback p)
  change (sectionsIso X R).hom.app F ≫ β.hom.app (op (⊤_ X.Etale)) ≫
      G.obj.map d.inv.op ≫ G.obj.map iZ.hom.op =
    (sectionsIso X R).hom.app F ≫ F.obj.map iX.hom.op ≫
      β.hom.app (op (identityEtale X)) ≫ G.obj.map (identityToPullback p).op
  have ht := β.hom.naturality iX.hom.op
  change F.obj.map iX.hom.op ≫ β.hom.app (op (identityEtale X)) =
    β.hom.app (op (⊤_ X.Etale)) ≫ G.obj.map ((etaleObjectPullback p).map iX.hom).op at ht
  rw [reassoc_of% ht, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  have h := (terminalIsTerminal.ofIso d.symm).hom_ext
    (iZ.hom ≫ d.inv) (identityToPullback p ≫ (etaleObjectPullback p).map iX.hom)
  rw [h]

variable {X Z : Scheme.{u}}

private abbrev stageToPullback (U : X.Etale) :
    identityEtale U.left ⟶ (etaleObjectPullback U.hom).obj U :=
  Etale.homToPullback U.hom (𝟙 U.left) rfl

private def stageObjectIso (U : X.Etale) :
    (EtalePullback.siteMap U.hom).obj (identityEtale U.left) ≅ U :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by simp [EtalePullback.siteMap])

private def stageEvaluation (U : X.Etale) (B : ModuleSheaf X R) :
    B.obj.obj (op U) ≅ ((inverseImage U.hom R).obj B).obj.obj (op (identityEtale U.left)) :=
  B.obj.mapIso (stageObjectIso U).op ≪≫
    ((sheafSections U.left.smallEtaleTopology (ModuleCat.{u} R)).obj
      (op (identityEtale U.left))).mapIso ((inverseImageIsoRestriction U.hom R).app B).symm

private lemma stageEvaluation_hom (U : X.Etale) (B : ModuleSheaf X R) :
    (stageEvaluation R U B).hom =
      ((inverseImageAdjunction U.hom R).unit.app B).hom.app (op U) ≫
        ((inverseImage U.hom R).obj B).obj.map (stageToPullback U).op := by
  let e := (inverseImageIsoRestriction U.hom R).app B
  let k := e.hom.hom.app (op (identityEtale U.left))
  have : IsIso k := inferInstanceAs (IsIso (((sheafSections _ _).obj
    (op (identityEtale U.left))).map e.hom))
  apply (cancel_mono k).mp
  have hn := e.hom.hom.naturality (stageToPullback U).op
  have hu := congrArg (fun a => a.hom.app (op U)) (inverseImageIsoRestriction_unit U.hom R B)
  change ((inverseImageAdjunction U.hom R).unit.app B).hom.app (op U) ≫
    e.hom.hom.app (op ((etaleObjectPullback U.hom).obj U)) =
    ((restrictionGeometricAdjunction U.hom (ModuleCat.{u} R)).unit.app B).hom.app (op U) at hu
  change B.obj.map (stageObjectIso U).hom.op ≫ e.inv.hom.app (op (identityEtale U.left)) ≫ k = _
  have he := congrArg (fun a => a.hom.app (op (identityEtale U.left))) e.inv_hom_id
  change e.inv.hom.app (op (identityEtale U.left)) ≫ k = 𝟙 _ at he
  rw [he]
  erw [Category.comp_id, Category.assoc, hn, ← Category.assoc, hu]
  change B.obj.map (stageObjectIso U).hom.op =
    B.obj.map ((EtalePullback.siteMapPullbackAdjunction U.hom).counit.app U).op ≫
      B.obj.map ((EtalePullback.siteMap U.hom).map (stageToPullback U)).op
  rw [← Functor.map_comp, ← op_comp]
  congr 2
  apply MorphismProperty.Over.Hom.ext
  change 𝟙 U.left = (stageToPullback U).left ≫ pullback.fst U.hom U.hom
  exact (Etale.homToPullback_left_fst (V := identityEtale U.left) (U := U)
    U.hom (𝟙 U.left) rfl).symm

/-- A section over the étale object `U` corresponds to a global section of the inverse image
on `U.left`. -/
def stageSections (U : X.Etale) (B : ModuleSheaf X R) :
    B.obj.obj (op U) ≅ (sections U.left R).obj ((inverseImage U.hom R).obj B) :=
  stageEvaluation R U B ≪≫ ((sectionsAtIdentity R U.left).app _).symm

private lemma identityToPullback_comp (U : X.Etale) (p : Z ⟶ U.left) :
    Etale.homToPullback (p ≫ U.hom) (V := identityEtale Z) (U := U) p (by simp) ≫
        (etaleObjectPullbackComp U.hom p).hom.app U =
      identityToPullback p ≫ (etaleObjectPullback p).map (stageToPullback U) := by
  let m := Etale.homToPullback (p ≫ U.hom) (V := identityEtale Z) (U := U) p (by simp)
  let c := (etaleObjectPullbackComp U.hom p).hom.app U
  let n := identityToPullback p ≫ (etaleObjectPullback p).map (stageToPullback U)
  have hmap := etaleObjectPullback_map_fst p (stageToPullback U)
  change ((etaleObjectPullback p).map (stageToPullback U)).left ≫
    pullback.fst (pullback.snd U.hom U.hom) p =
      pullback.fst (𝟙 U.left) p ≫ (stageToPullback U).left at hmap
  have ha := Etale.homToPullback_left_fst (V := identityEtale U.left) (U := U) U.hom
    (𝟙 U.left) rfl
  have hb := Etale.homToPullback_left_snd (V := identityEtale U.left) (U := U) U.hom
    (𝟙 U.left) rfl
  change (stageToPullback U).left ≫ pullback.snd U.hom U.hom = 𝟙 U.left at hb
  have hp := Etale.homToPullback_left_fst (V := identityEtale Z) (U := identityEtale U.left) p p
    (by simp)
  change (identityToPullback p).left ≫ pullback.fst (𝟙 U.left) p = p at hp
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · change (m.left ≫ c.left ≫ pullback.fst (pullback.snd U.hom U.hom) p) ≫
          pullback.fst U.hom U.hom =
        n.left ≫ pullback.fst (pullback.snd U.hom U.hom) p ≫ pullback.fst U.hom U.hom
      simp only [Category.assoc, n, m, c, Etale.etale_comp_left,
        etaleObjectPullbackComp_hom_fst_fst, Etale.homToPullback_left_fst,
        reassoc_of% hmap, ha, Category.comp_id]
      exact hp.symm
    · change (m.left ≫ c.left ≫ pullback.fst (pullback.snd U.hom U.hom) p) ≫
          pullback.snd U.hom U.hom =
        n.left ≫ pullback.fst (pullback.snd U.hom U.hom) p ≫ pullback.snd U.hom U.hom
      simp only [Category.assoc, n, m, c, Etale.etale_comp_left,
        etaleObjectPullbackComp_hom_fst_snd, Etale.homToPullback_left_snd_assoc,
        reassoc_of% hmap, hb, Category.comp_id,
        show (identityEtale Z).hom = 𝟙 Z from rfl]
      exact (Category.id_comp p).trans hp.symm
  · exact (MorphismProperty.Over.w (m ≫ c)).trans (MorphismProperty.Over.w n).symm

set_option maxHeartbeats 600000 in
/-- The section pullback along a map to an étale object agrees with the unit of the composite
base map followed by restriction to the identity étale object. -/
lemma stageSections_pullback (U : X.Etale) (p : Z ⟶ U.left) (g : Z ⟶ X) (h : p ≫ U.hom = g)
    (B : ModuleSheaf X R) :
    (stageSections R U B).hom ≫
        sectionsPullbackWithCoefficients p R
          (((inverseImageComp R U.hom p).app B ≪≫ (inverseImageCongr R h).app B).hom) ≫
        (sectionsAtIdentity R Z).hom.app ((inverseImage g R).obj B) =
      ((inverseImageAdjunction g R).unit.app B).hom.app (op U) ≫
        ((inverseImage g R).obj B).obj.map
          (Etale.homToPullback g (V := identityEtale Z) (U := U) p (by simpa using h)).op := by
  subst g
  simp only [inverseImageCongr_refl, Iso.trans_hom]
  change (stageSections R U B).hom ≫ sectionsPullbackWithCoefficients p R
    ((inverseImageComp R U.hom p).hom.app B ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id]
  let α := (inverseImageComp R U.hom p).hom.app B
  let F := (inverseImage U.hom R).obj B
  let G := (inverseImage (p ≫ U.hom) R).obj B
  let η := (inverseImageAdjunction p R).unit.app F
  let m := Etale.homToPullback (p ≫ U.hom) (V := identityEtale Z) (U := U) p (by simp)
  rw [sectionsPullbackWithCoefficients_atIdentity]
  simp only [stageSections, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.app_inv, Iso.inv_hom_id_app_assoc]
  rw [stageEvaluation_hom]
  change _ ≫ (F.obj.map (stageToPullback U).op ≫
      (η.hom.app (op (identityEtale U.left)) ≫ α.hom.app
        (op ((etaleObjectPullback p).obj (identityEtale U.left))))) ≫
      G.obj.map (identityToPullback p).op = _
  have hn := η.hom.naturality (stageToPullback U).op
  change F.obj.map (stageToPullback U).op ≫ η.hom.app (op (identityEtale U.left)) =
    η.hom.app (op ((etaleObjectPullback U.hom).obj U)) ≫
      ((inverseImage p R).obj F).obj.map ((etaleObjectPullback p).map (stageToPullback U)).op at hn
  have hnα := α.hom.naturality ((etaleObjectPullback p).map (stageToPullback U)).op
  simp only [Category.assoc]
  rw [reassoc_of% hn, reassoc_of% hnα, ← Functor.map_comp, ← op_comp,
    ← identityToPullback_comp, op_comp, Functor.map_comp]
  have hc := congrArg (fun a => a.hom.app (op U)) (inverseImageComposition_unit R U.hom p B)
  have hc' := congrArg (fun a => a ≫ G.obj.map m.op) hc
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    EtaleDirectImage.directImage_map_app, EtaleDirectImage.directImageComp_hom_app_hom_app,
    Category.assoc] at hc'
  exact hc'

/-- Evaluation of `stageSections_pullback` on a section of the original sheaf. -/
lemma stageSections_pullback_apply (U : X.Etale) (p : Z ⟶ U.left) (g : Z ⟶ X)
    (h : p ≫ U.hom = g) (B : ModuleSheaf X R) (s : B.obj.obj (op U)) :
    let α := ((inverseImageComp R U.hom p).app B ≪≫ (inverseImageCongr R h).app B).hom
    ((sectionsAtIdentity R Z).hom.app ((inverseImage g R).obj B)).hom
      ((sectionsPullbackWithCoefficients p R α).hom ((stageSections R U B).hom.hom s)) =
      (((inverseImage g R).obj B).obj.map
        (Etale.homToPullback g (V := identityEtale Z) (U := U) p (by simpa using h)).op).hom
        ((((inverseImageAdjunction g R).unit.app B).hom.app (op U)).hom s) := by
  have he := congrArg (fun k => k.hom s) (stageSections_pullback R U p g h B)
  exact he

/-- The coefficient comparison commutes with the unit evaluated on `U` and its restriction
along any map to the base change of `U`. -/
lemma liftInverseImageComparison_restrict (g : Z ⟶ X) (B : ModuleSheaf X R)
    {U : X.Etale} {V : Z.Etale} (a : V ⟶ (etaleObjectPullback g).obj U) :
    let C := (Etale.upperStar AddCommGrpCat.{u + 1} g).obj ((liftModuleSheaf R X).obj B)
    let η := (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app
      ((liftModuleSheaf R X).obj B)
    η.hom.app (op U) ≫ C.obj.map a.op ≫ (liftInverseImageComparison R g B).hom.app (op V) =
      (liftedCoefficients R).map (((inverseImageAdjunction g R).unit.app B).hom.app (op U) ≫
        ((inverseImage g R).obj B).obj.map a.op) := by
  dsimp only
  let β := liftInverseImageComparison R g B
  have hu := congrArg (fun k => k.hom.app (op U)) (liftInverseImageComparison_unit R g B)
  change _ ≫ β.hom.app (op ((etaleObjectPullback g).obj U)) = _ at hu
  simp only [Functor.map_comp]
  rw [β.hom.naturality a.op, ← Category.assoc, hu]
  rfl

/-- At the level of elements, the lifted comparison sends an abelian section pullback to
its module counterpart. -/
lemma liftInverseImageComparison_pullSection_apply
    (g : Z ⟶ X) (B : ModuleSheaf X R) {U : X.Etale} {V : Z.Etale}
    (p : V.left ⟶ U.left) (h : p ≫ U.hom = V.hom ≫ g) (s : B.obj.obj (op U)) :
    ((liftInverseImageComparison R g B).hom.app (op V)).hom
      (Etale.pullSection g ((liftModuleSheaf R X).obj B) p h (ULift.up s)) =
      (ULift.up ((((inverseImage g R).obj B).obj.map (Etale.homToPullback g p h).op).hom
        ((((inverseImageAdjunction g R).unit.app B).hom.app (op U)).hom s)) :
        ULift.{u + 1} _) := by
  have he := liftInverseImageComparison_restrict R g B (Etale.homToPullback g p h)
  exact congrArg (fun k => k.hom (ULift.up s)) he

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel
