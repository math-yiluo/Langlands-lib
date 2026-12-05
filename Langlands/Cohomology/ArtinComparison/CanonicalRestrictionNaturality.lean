import Langlands.Cohomology.ArtinComparison.CanonicalComparison
import Langlands.Cohomology.ArtinComparison.ClassicalRestrictionAdjunction
import Langlands.Cohomology.TopologicalCohomologyPullback
import Langlands.Topology.LocalHomeomorphPullbackSections

/-! # Naturality on sections for the canonical Artin comparison -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtalePullback (sectionsMap terminalSectionsMap siteMap)
open Langlands.Cohomology.TopologicalDerivedSections (sectionsPullback)
open TopCat.LocalHomeomorphOver (opensSheafEquiv opensInclusion restrictionIsoOrdinary
  topRestrictionArrow pullbackOpenSection_top siteRestriction)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section TerminalEvaluation

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

private theorem directImageSectionsIso_hom_app
    (H : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) :
    (directImageSectionsIso X R).hom.app H =
      (sectionsIso X.left R).hom.app ((directImage X R).obj H) ≫
        ((opensSheafEquiv (complexPoints X) (ModuleCat.{0} R)).functor.obj
          H).obj.map (terminalObjectIso X).hom.op ≫
        ((opensSheafEquiv (complexPoints X) (ModuleCat.{0} R)).unitIso.inv.app
          H).hom.app (op ⊤) := by
  let E := opensSheafEquiv (complexPoints X) (ModuleCat.{0} R)
  let Γ := sheafSections (TopCat.LocalHomeomorphOver.topology (complexPoints X)) (ModuleCat.{0} R)
  let Γord := Langlands.Sheaf.CompactSupport.globalSections (X := complexPoints X) (R := R)
  let e : Γ.obj (op ((opensInclusion (complexPoints X)).obj ⊤)) ≅ E.inverse ⋙ Γord :=
    NatIso.ofComponents (fun S => Iso.refl _) (by intros; rfl)
  change (Functor.isoWhiskerLeft (directImage X R) (sectionsIso X.left R) ≪≫
    (Functor.isoWhiskerLeft E.functor (Γ.mapIso (terminalObjectIso X).op ≪≫ e) ≪≫
      (Functor.associator E.functor E.inverse Γord).symm ≪≫
      Functor.isoWhiskerRight E.unitIso.symm Γord ≪≫ Functor.leftUnitor Γord)).hom.app H = _
  simp [e]
  rfl

end TerminalEvaluation

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (U : X.left.Etale)
  (R : Type) [CommRing R]

set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "A" => (classicalSiteMap X).obj U
set_option hygiene false in
local notation "T" => restrictToEtaleObject X R U
set_option hygiene false in
local notation "C" Z:max => Langlands.Sheaf.CompactSupport.globalSections
  (X := complexPoints Z) (R := R)
set_option hygiene false in
local notation "M" => ModuleCat.{0} R
set_option hygiene false in
local notation "B" => restrictionIsoOrdinary (A).hom (A).prop R

private instance : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

/-- Ordinary pullback of sections to the complex points of a small étale object,
using the local-homeomorphism restriction functor on the target. -/
def sectionsRestrictToEtaleObject : C X ⟶ T ⋙ C Y :=
  sectionsPullback R (A).hom ≫ Functor.whiskerRight (B).inv (C Y)

set_option maxHeartbeats 650000 in
private theorem sectionsRestrictToEtaleObject_app
    (H : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) :
    (sectionsRestrictToEtaleObject X U R).app H =
      ((opensSheafEquiv (complexPoints X) (M)).unitIso.hom.app H).hom.app (op ⊤) ≫
        ((opensSheafEquiv (complexPoints X) (M)).functor.obj H).obj.map
          (topRestrictionArrow (A).hom (A).prop).op := by
  let E := opensSheafEquiv (complexPoints X) (M)
  let h := (E.unitIso.hom.app H).hom.app (op ⊤)
  let r := (E.functor.obj H).obj.map (topRestrictionArrow (A).hom (A).prop).op
  let b := ((B).hom.app H).hom.app (op ⊤)
  let bi := ((B).inv.app H).hom.app (op ⊤)
  change (sectionsPullback R (A).hom).app H ≫ bi = h ≫ r
  have hp := pullbackOpenSection_top (A).hom (A).prop R H
  rw [TopCat.Sheaf.pullbackOpenSection_eq_unit] at hp
  change (sectionsPullback R (A).hom).app H = h ≫ r ≫ b at hp
  have hc : b ≫ bi = 𝟙 _ := by
    change ((B).hom.app H).hom.app (op ⊤) ≫ ((B).inv.app H).hom.app (op ⊤) = _
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom,
      Iso.hom_inv_id_app]
    rfl
  rw [hp]
  simp only [Category.assoc]
  rw [hc]
  exact congrArg (h ≫ ·) (Category.comp_id r)

set_option maxHeartbeats 1400000 in
/-- The direct-image isomorphism on global sections commutes with the
étale and ordinary restriction maps. -/
theorem directImageSectionsIso_restriction
    (H : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) :
    (sectionsMap U.hom R).app ((directImage X R).obj H) ≫
        (sections (Y).left R).map ((siteRestrictionDirectImageIso X U R).hom.app H) ≫
        (directImageSectionsIso Y R).hom.app ((T).obj H) =
      (directImageSectionsIso X R).hom.app H ≫ (sectionsRestrictToEtaleObject X U R).app H := by
  let ET := opensSheafEquiv (complexPoints X) (M)
  let ES := opensSheafEquiv (complexPoints Y) (M)
  let L := TopCat.LocalHomeomorphOver.post (A).hom (A).prop
  let S := ET.functor.obj H
  let K := (siteRestriction (A).hom (A).prop R).obj S
  let β := ⊤_ (Y).left.Etale
  let k := terminal.from ((siteMap U.hom).obj β)
  let θ := (classicalSiteMapPostIso X U).inv.app β
  let eX := terminalObjectIso X
  let eY := terminalObjectIso Y
  let δ := (siteRestrictionDirectImageIso X U R).hom.app H
  let d := (sectionsIso X.left R).hom.app ((directImage X R).obj H)
  let F' := (Langlands.Geometry.EtalePullback.restriction U.hom (M)).obj
    ((directImage X R).obj H)
  let H' := (directImage Y R).obj ((T).obj H)
  have hδ : δ.hom.app (op β) =
      S.obj.map θ.op ≫ (ES.counitIso.inv.app K).hom.app
        (op ((classicalSiteMap Y).obj β)) := rfl
  have hΓ : (sectionsIso (Y).left R).inv.app F' ≫
      (sections (Y).left R).map δ ≫
      (sectionsIso (Y).left R).hom.app H' =
        δ.hom.app (op β) := by
    have hn : (sections (Y).left R).map δ ≫ (sectionsIso (Y).left R).hom.app H' =
        (sectionsIso (Y).left R).hom.app F' ≫ δ.hom.app (op β) :=
      (sectionsIso (Y).left R).hom.naturality δ
    rw [hn, Iso.inv_hom_id_app_assoc]
  have hunit : (ES.unitIso.inv.app (ES.inverse.obj K)).hom.app (op ⊤) =
      (ES.counitIso.hom.app K).hom.app (op ((opensInclusion (complexPoints Y)).obj ⊤)) :=
    congr_app (congrArg InducedCategory.Hom.hom (ES.unitInv_app_inverse K)) (op ⊤)
  have hcancel : (ES.counitIso.inv.app K).hom.app (op ((classicalSiteMap Y).obj β)) ≫
      (ES.counitIso.hom.app K).hom.app (op ((classicalSiteMap Y).obj β)) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app]
    rfl
  have hY : (ES.counitIso.inv.app K).hom.app (op ((classicalSiteMap Y).obj β)) ≫
      (ES.functor.obj (ES.inverse.obj K)).obj.map eY.hom.op ≫
      (ES.unitIso.inv.app (ES.inverse.obj K)).hom.app (op ⊤) =
        S.obj.map (L.map eY.hom).op := by
    have hn : (ES.functor.obj (ES.inverse.obj K)).obj.map eY.hom.op ≫
        (ES.counitIso.hom.app K).hom.app (op ((opensInclusion (complexPoints Y)).obj ⊤)) =
        (ES.counitIso.hom.app K).hom.app (op ((classicalSiteMap Y).obj β)) ≫
          S.obj.map (L.map eY.hom).op := (ES.counitIso.hom.app K).hom.naturality eY.hom.op
    rw [hunit, hn, ← Category.assoc, hcancel, Category.id_comp]
  have hcancelX : (ET.unitIso.inv.app H).hom.app (op ⊤) ≫
      (ET.unitIso.hom.app H).hom.app (op ⊤) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app]
    rfl
  have hterminal : L.map eY.hom ≫ θ ≫ (classicalSiteMap X).map k =
      topRestrictionArrow (A).hom (A).prop ≫ eX.hom :=
    (isLimitOfHasTerminalOfPreservesLimit (classicalSiteMap X)).hom_ext _ _
  let q := (ES.functor.obj (ES.inverse.obj K)).obj.map eY.hom.op ≫
    (ES.unitIso.inv.app (ES.inverse.obj K)).hom.app (op ⊤)
  have hΓq : (sectionsIso (Y).left R).inv.app F' ≫ (sections (Y).left R).map δ ≫
      (sectionsIso (Y).left R).hom.app H' ≫ q = δ.hom.app (op β) ≫ q := by
    simpa only [Category.assoc] using congrArg (· ≫ q) hΓ
  have hlhs : (sectionsMap U.hom R).app ((directImage X R).obj H) ≫
        (sections (Y).left R).map δ ≫ (directImageSectionsIso Y R).hom.app ((T).obj H) =
      d ≫ S.obj.map ((classicalSiteMap X).map k).op ≫ S.obj.map θ.op ≫
        S.obj.map (L.map eY.hom).op := by
    rw [directImageSectionsIso_hom_app Y R ((T).obj H)]
    change (d ≫ S.obj.map ((classicalSiteMap X).map k).op ≫
      (sectionsIso (Y).left R).inv.app F') ≫ (sections (Y).left R).map δ ≫
      (sectionsIso (Y).left R).hom.app H' ≫ q = _
    simp only [Category.assoc]
    rw [hΓq, hδ, Category.assoc]
    exact congrArg (fun p => d ≫ S.obj.map ((classicalSiteMap X).map k).op ≫ S.obj.map θ.op ≫ p) hY
  rw [hlhs, directImageSectionsIso_hom_app X R H, sectionsRestrictToEtaleObject_app X U R H]
  change d ≫ S.obj.map ((classicalSiteMap X).map k).op ≫ S.obj.map θ.op ≫
    S.obj.map (L.map eY.hom).op =
    (d ≫ S.obj.map eX.hom.op ≫ (ET.unitIso.inv.app H).hom.app (op ⊤)) ≫
      (ET.unitIso.hom.app H).hom.app (op ⊤) ≫ S.obj.map (topRestrictionArrow (A).hom (A).prop).op
  simp only [Category.assoc]
  rw [reassoc_of% hcancelX]
  have he := congrArg (fun j => S.obj.map j.op) hterminal
  simp only [op_comp, Functor.map_comp, Category.assoc] at he
  exact congrArg (d ≫ ·) he

set_option maxHeartbeats 800000 in
/-- The canonical Artin map on sections commutes with pullback to an étale object. -/
theorem sectionsComparison_restriction (F : ModuleSheaf X.left R) :
    (sectionsMap U.hom R).app F ≫ (sectionsComparison Y R).app
        ((Langlands.Geometry.EtalePullback.restriction U.hom (M)).obj F) =
      (sectionsComparison X R).app F ≫
        (sectionsRestrictToEtaleObject X U R).app ((inverseImage X R).obj F) ≫
        (C Y).map ((inverseImageRestrictionIso X U R).hom.app F) := by
  let P := Langlands.Geometry.EtalePullback.restriction U.hom (M)
  let H := (inverseImage X R).obj F
  let φ := (inverseImageRestrictionIso X U R).hom.app F
  let δ := (siteRestrictionDirectImageIso X U R).hom.app H
  let η := (adjunction X R).unit.app F
  let Γ := sections (Y).left R
  let d := (directImageSectionsIso Y R).hom
  let s := sectionsMap U.hom R
  have hφ : Γ.map ((directImage Y R).map φ) ≫ d.app
      ((inverseImage Y R).obj (P.obj F)) = d.app ((T).obj H) ≫
        (C Y).map φ := d.naturality φ
  have hη : (sections X.left R).map η ≫ s.app ((directImage X R).obj H) =
      s.app F ≫ Γ.map (P.map η) := s.naturality η
  have hunit : P.map η ≫ δ ≫ (directImage Y R).map φ =
      (adjunction Y R).unit.app (P.obj F) := inverseImageRestrictionIso_unit X U R F
  have hs : s.app ((directImage X R).obj H) ≫ Γ.map δ ≫ d.app ((T).obj H) =
      (directImageSectionsIso X R).hom.app H ≫
        (sectionsRestrictToEtaleObject X U R).app H := directImageSectionsIso_restriction X U R H
  rw [sectionsComparison_app X R, sectionsComparison_app Y R]
  change s.app F ≫ (Γ.map ((adjunction Y R).unit.app (P.obj F)) ≫
    d.app ((inverseImage Y R).obj (P.obj F))) =
    ((sections X.left R).map η ≫ (directImageSectionsIso X R).hom.app H) ≫
      (sectionsRestrictToEtaleObject X U R).app H ≫ (C Y).map φ
  rw [← hunit, Γ.map_comp, Γ.map_comp]
  simp only [Category.assoc]
  rw [hφ, ← reassoc_of% hη]
  calc
    _ = (sections X.left R).map η ≫
        (s.app ((directImage X R).obj H) ≫ Γ.map δ ≫
          d.app ((T).obj H)) ≫ (C Y).map φ := by
      simp only [Category.assoc]
    _ = _ := by rw [hs, Category.assoc]

end Langlands.Cohomology.ArtinComparison
