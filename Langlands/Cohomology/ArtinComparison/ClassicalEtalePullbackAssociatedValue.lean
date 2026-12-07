import Langlands.Cohomology.ArtinComparison.ClassicalAssociatedTransportSections
import Langlands.Cohomology.ArtinComparison.CanonicalEtalePullback
import Langlands.Topology.LocalHomeomorphOpenPullbackSections
import Langlands.Topology.LocalHomeomorphOpenProduct

/-! # Classical pullback of associated sections along an étale map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.Shimura.Coefficients
open Langlands.Geometry.EtalePullback
open Langlands.Geometry.EtaleDerivedSections (ModuleSheaf)
open Langlands.Geometry.EtaleInverseImage (inverseImageIsoRestriction)
open TopCat.LocalHomeomorphOver

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.ArtinComparison

local notation "CP" => Langlands.AlgebraicGeometry.PointTopology.schemePointTopCatFunctor ℂ ℂ

section SourceOver

variable {X Y : Over (Spec (.of ℂ))} (f : Y ⟶ X) [Etale f.left] (R : Type) [CommRing R]
  {G H : Type} [Group G] [Group H]
  {V : Action X.left.Etale G} {V' : Action Y.left.Etale H}
  {M : Action (ModuleCat.{0} R) G} {M' : Action (ModuleCat.{0} R) H}
  (t : EtaleTransportDatum (R := R) f.left V V' M M')

/-- The map from the common cover of an étale transport datum to the source
cover, as a morphism of complex schemes. -/
def classicalTransportSourceOver :
    Over.mk (t.cover.V.hom ≫ Y.hom) ⟶ Over.mk (V.V.hom ≫ X.hom) :=
  Over.homMk t.toSourcePost.left (by
    change t.toSourcePost.left ≫ V.V.hom ≫ X.hom = t.cover.V.hom ≫ Y.hom
    rw [← Category.assoc, MorphismProperty.Over.w t.toSourcePost]
    change (t.cover.V.hom ≫ f.left) ≫ X.hom = _
    rw [Category.assoc, Over.w f])

end SourceOver

section Chart

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]
  (U : X.left.Etale)

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "T(" X ")" => topology (complexPoints X)
set_option hygiene false in
local notation "A(" X ")" => classicalSiteMap X
set_option hygiene false in
local notation "E(" X ")" => opensSheafEquiv (complexPoints X) Mod
set_option hygiene false in
local notation "L(" X ")" => inverseImage X R ⋙ (E(X)).functor
set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "Acl" => (A(X)).obj U
set_option hygiene false in
local notation "Q" => post (Acl).hom (Acl).prop
set_option hygiene false in
local notation "Q*" => (Q).sheafPushforwardContinuous Mod T(Y) T(X)
set_option hygiene false in
local notation "WX(" O ")" => (opensInclusion (complexPoints X)).obj O
set_option hygiene false in
local notation "WY(" O ")" => (opensInclusion (complexPoints Y)).obj O
set_option hygiene false in
local notation "Bo" => restrictionIsoOrdinary (Acl).hom (Acl).prop R
set_option hygiene false in
local notation "ξ" => classicalLocalHomeomorphRestrictionIso X R U
set_option hygiene false in
local notation "ρ" => inverseImageRestrictionIso X U R
set_option hygiene false in
local notation "pre(" O ")" => (Opens.map (Acl).hom).obj O
set_option hygiene false in
local notation "k(" O ")" => openRestrictionArrow (Acl).hom (Acl).prop O

private instance classicalPullbackValue_locallyOfFiniteType : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

local instance classicalPullbackValuePostContinuous : (Q).IsContinuous T(Y) T(X) :=
  post_isContinuous (Acl).hom (Acl).prop

/-- The restriction comparison on the site of local homeomorphisms is the inverse counit
followed by the image of the ordinary restriction comparison. -/
theorem classicalLocalHomeomorphRestrictionIso_hom_app_eq (F : ModuleSheaf X.left R) :
    (ξ).hom.app F =
      (E(Y)).counitIso.inv.app ((Q*).obj ((L(X)).obj F)) ≫ (E(Y)).functor.map ((ρ).hom.app F) := by
  simp only [classicalLocalHomeomorphRestrictionIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
    Functor.rightUnitor_inv_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id]
  erw [(E(Y)).functor.map_id, Category.id_comp]
  rfl

variable {G H : Type} [Group G] [Group H]
  {V : Action X.left.Etale G} {V' : Action (Y).left.Etale H}
  {M : Action Mod G} {M' : Action Mod H}
  (hV : IsFiniteGeometricTorsor X.left V) (hV' : IsFiniteGeometricTorsor (Y).left V')
  (t : EtaleTransportDatum (R := R) U.hom V V' M M')

set_option hygiene false in
local notation "AS(" X "," V "," M ")" => (etaleAssociatedFunctor (X : Over (Spec (.of ℂ))).left V).obj M
set_option hygiene false in
local notation "AC(" X "," V "," M ")" => (constantAssociatedFunctor T(X) V).obj M
set_option hygiene false in
local notation "Vcl" => ((A(X)).mapAction G).obj V
set_option hygiene false in
local notation "Wcl" => ((A(Y)).mapAction H).obj V'
set_option hygiene false in
local notation "Bcl" => (A(Y)).obj t.cover.V
set_option hygiene false in
local notation "valOld" => (inverseImageAssociatedIso X R V hV).app M
set_option hygiene false in
local notation "valNew" => (inverseImageAssociatedIso Y R V' hV').app M'
set_option hygiene false in
local notation "φ" => classicalAssociatedTransportMap X R U (hV := hV) (hV' := hV') t
set_option hygiene false in
local notation "sourceMap" => classicalTransportSourceOnCover X R U t

/-- Pull back a classical section along the chart and apply the analytified transport. -/
def classicalChartTransportSection (O : Opens (complexPoints X)) :
    ((inverseImage X R).obj AS(X,V,M)).obj.obj (op O) ⟶
      ((inverseImage Y R).obj AS(Y,V',M')).obj.obj (op (pre(O))) :=
  TopCat.Sheaf.pullbackOpenSection (Acl).hom ((inverseImage X R).obj AS(X,V,M)) O ≫
    ((Bo).inv.app ((inverseImage X R).obj AS(X,V,M))).hom.app (op (pre(O))) ≫
    ((ρ).hom.app AS(X,V,M)).hom.app (op (pre(O))) ≫
    ((inverseImage Y R).map (t.sheafMap hV')).hom.app (op (pre(O)))

/-- On an open, the classical transport map applied to the restriction of an
analytified section is the analytified transport of its ordinary pullback. -/
theorem classicalAssociatedTransportMap_openRestriction (O : Opens (complexPoints X)) :
    ((E(X)).unitIso.hom.app ((inverseImage X R).obj AS(X,V,M))).hom.app (op O) ≫
        (valOld).hom.hom.app (op (WX(O))) ≫ (AC(X,Vcl,M)).obj.map (k(O)).op ≫
        (φ).hom.app (op (WY(pre(O)))) =
      classicalChartTransportSection X R U hV' t O ≫
        ((E(Y)).unitIso.hom.app ((inverseImage Y R).obj AS(Y,V',M'))).hom.app (op (pre(O))) ≫
        (valNew).hom.hom.app (op (WY(pre(O)))) := by
  let F := AS(X,V,M)
  let Hx := (inverseImage X R).obj F
  let VV := (Q*).obj ((L(X)).obj F)
  let W' := WY(pre(O))
  let e := (ρ).hom.app F
  let sm := t.sheafMap hV'
  have hnat : (valOld).hom.hom.app (op (WX(O))) ≫ (AC(X,Vcl,M)).obj.map (k(O)).op =
      ((L(X)).obj F).obj.map (k(O)).op ≫ (valOld).hom.hom.app (op ((Q).obj W')) :=
    ((valOld).hom.hom.naturality (k(O)).op).symm
  have hinv : (valOld).hom.hom.app (op ((Q).obj W')) ≫ (valOld).inv.hom.app (op ((Q).obj W')) =
      𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]
    rfl
  have hφ : (φ).hom.app (op W') = (valOld).inv.hom.app (op ((Q).obj W')) ≫
      ((ξ).hom.app F).hom.app (op W') ≫ ((L(Y)).map sm).hom.app (op W') ≫
        (valNew).hom.hom.app (op W') := rfl
  have hξ : ((ξ).hom.app F).hom.app (op W') =
      ((E(Y)).counitIso.inv.app VV).hom.app (op W') ≫ ((E(Y)).functor.map e).hom.app (op W') := by
    rw [classicalLocalHomeomorphRestrictionIso_hom_app_eq]
    rfl
  have hpb := pullbackOpenSection_of_localHomeomorph (Acl).hom (Acl).prop R Hx O
  have hB : ((Bo).hom.app Hx).hom.app (op (pre(O))) ≫ ((Bo).inv.app Hx).hom.app (op (pre(O))) =
      𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app]
    rfl
  have hunitE : ((E(Y)).unitIso.hom.app ((E(Y)).inverse.obj VV)).hom.app (op (pre(O))) =
      ((E(Y)).counitIso.inv.app VV).hom.app (op W') :=
    congr_app (congrArg InducedCategory.Hom.hom ((E(Y)).unit_app_inverse VV)) (op (pre(O)))
  have hu1 : ((inverseImage Y R).map sm).hom.app (op (pre(O))) ≫
      ((E(Y)).unitIso.hom.app ((inverseImage Y R).obj AS(Y,V',M'))).hom.app (op (pre(O))) =
      ((E(Y)).unitIso.hom.app ((inverseImage Y R).obj ((restriction U.hom Mod).obj F))).hom.app
          (op (pre(O))) ≫ ((L(Y)).map sm).hom.app (op W') :=
    congr_app (congrArg InducedCategory.Hom.hom
      ((E(Y)).unitIso.hom.naturality ((inverseImage Y R).map sm))) (op (pre(O)))
  have hu2 : e.hom.app (op (pre(O))) ≫
      ((E(Y)).unitIso.hom.app ((inverseImage Y R).obj ((restriction U.hom Mod).obj F))).hom.app
          (op (pre(O))) =
      ((E(Y)).unitIso.hom.app ((E(Y)).inverse.obj VV)).hom.app (op (pre(O))) ≫
        ((E(Y)).functor.map e).hom.app (op W') :=
    congr_app (congrArg InducedCategory.Hom.hom ((E(Y)).unitIso.hom.naturality e)) (op (pre(O)))
  change ((E(X)).unitIso.hom.app Hx).hom.app (op O) ≫
      (valOld).hom.hom.app (op (WX(O))) ≫ (AC(X,Vcl,M)).obj.map (k(O)).op ≫
        (φ).hom.app (op W') =
    (TopCat.Sheaf.pullbackOpenSection (Acl).hom Hx O ≫
      ((Bo).inv.app Hx).hom.app (op (pre(O))) ≫ e.hom.app (op (pre(O))) ≫
        ((inverseImage Y R).map sm).hom.app (op (pre(O)))) ≫
      ((E(Y)).unitIso.hom.app ((inverseImage Y R).obj AS(Y,V',M'))).hom.app (op (pre(O))) ≫
      (valNew).hom.hom.app (op W')
  rw [reassoc_of% hnat, hφ, reassoc_of% hinv, hξ, hpb]
  simp only [Category.assoc]
  rw [reassoc_of% hB]
  erw [reassoc_of% hu1, reassoc_of% hu2, hunitE]
  rfl

/-- On a point of the common cover over the preimage of an open, the analytified
transport of the ordinary pullback of a classical section takes the value of the
coefficient morphism at the corresponding source point. -/
theorem classicalChartTransportSection_value (O : Opens (complexPoints X))
    (s : ((inverseImage X R).obj AS(X,V,M)).obj.obj (op O))
    (x : (Bcl ⨯ WY(pre(O))).left) :
    constantAssociatedSectionFunction R Wcl M' (WY(pre(O)))
        ((valNew).hom.hom.app (op (WY(pre(O))))
          (((E(Y)).unitIso.hom.app ((inverseImage Y R).obj AS(Y,V',M'))).hom.app (op (pre(O)))
            (classicalChartTransportSection X R U hV' t O s)))
        ((prod.map ((A(Y)).map t.toTarget) (𝟙 _)).left x) =
      t.coefficient (constantAssociatedSectionFunction R Vcl M (WX(O))
        ((valOld).hom.hom.app (op (WX(O)))
          (((E(X)).unitIso.hom.app ((inverseImage X R).obj AS(X,V,M))).hom.app (op O) s))
        ((prod.map (𝟙 (Vcl).V) (k(O))).left
          ((sitePostProductHom (Q) sourceMap (WY(pre(O)))).left x))) := by
  have h := ConcreteCategory.congr_hom
    (classicalAssociatedTransportMap_openRestriction X R U hV hV' t O) s
  simp only [CategoryTheory.comp_apply] at h
  refine (congrArg (fun v => constantAssociatedSectionFunction R Wcl M' (WY(pre(O))) v
    ((prod.map ((A(Y)).map t.toTarget) (𝟙 _)).left x)) h.symm).trans ?_
  refine (classicalAssociatedTransportMap_value X R U (hV := hV) (hV' := hV') t (WY(pre(O))) _
    x).trans ?_
  exact congrArg t.coefficient
    (constantAssociatedSectionFunction_restrict R Vcl M (WX(O)) (k(O)) _ _)

local instance classicalPullbackValue_etale : Etale ((complexEtaleOver X).obj U).hom.left :=
  U.prop

/-- On a classical chart, the classical étale pullback comparison followed by the
transport of associated sheaves is the chart transport of sections. -/
theorem classicalEtalePullbackChart_section (O : Opens (complexPoints X))
    (s : ((inverseImage X R).obj AS(X,V,M)).obj.obj (op O)) :
    ((inverseImage Y R).map ((inverseImageIsoRestriction U.hom R).hom.app AS(X,V,M) ≫
        t.sheafMap hV')).hom.app (op (pre(O)))
      (((classicalEtalePullbackIso ((complexEtaleOver X).obj U).hom R).hom.app
          AS(X,V,M)).hom.app (op (pre(O)))
        (TopCat.Sheaf.pullbackOpenSection (Acl).hom ((inverseImage X R).obj AS(X,V,M)) O s)) =
      classicalChartTransportSection X R U hV' t O s := by
  have hmor : (classicalEtalePullbackIso ((complexEtaleOver X).obj U).hom R).hom.app AS(X,V,M) ≫
      (inverseImage Y R).map ((inverseImageIsoRestriction U.hom R).hom.app AS(X,V,M) ≫
        t.sheafMap hV') =
      (Bo).inv.app ((inverseImage X R).obj AS(X,V,M)) ≫ (ρ).hom.app AS(X,V,M) ≫
        (inverseImage Y R).map (t.sheafMap hV') := by
    change ((Bo).inv.app ((inverseImage X R).obj AS(X,V,M)) ≫ (ρ).hom.app AS(X,V,M) ≫
        (inverseImage Y R).map ((inverseImageIsoRestriction U.hom R).inv.app AS(X,V,M))) ≫ _ = _
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have h := ConcreteCategory.congr_hom (congr_app (congrArg (fun a => a.hom) hmor) (op (pre(O))))
    (TopCat.Sheaf.pullbackOpenSection (Acl).hom ((inverseImage X R).obj AS(X,V,M)) O s)
  exact h

/-- On complex points, the source map of the common cover in the chart is the
complex-point map of the scheme morphism to the source cover. -/
theorem classicalTransportSourceOnCover_left :
    (sourceMap).left = (CP).map (classicalTransportSourceOver ((complexEtaleOver X).obj U).hom R t) := by
  change (CP).map _ ≫ (CP).map _ = _
  rw [← Functor.map_comp]
  congr 1

/-- The pointwise chart statement, with the points of the products over the open
and its preimage specified by their first coordinates. -/
theorem classicalEtalePullbackChart_value (O : Opens (complexPoints X))
    (s : ((inverseImage X R).obj AS(X,V,M)).obj.obj (op O)) (x : (Bcl).left)
    (y : ((Wcl).V ⨯ WY(pre(O))).left) (y' : ((Vcl).V ⨯ WX(O)).left)
    (hy : (prod.fst : (Wcl).V ⨯ WY(pre(O)) ⟶ _).left y = ((A(Y)).map t.toTarget).left x)
    (hy' : (prod.fst : (Vcl).V ⨯ WX(O) ⟶ _).left y' =
      (CP).map (classicalTransportSourceOver ((complexEtaleOver X).obj U).hom R t) x) :
    constantAssociatedSectionFunction R Wcl M' (WY(pre(O)))
        ((valNew).hom.hom.app (op (WY(pre(O))))
          (((E(Y)).unitIso.hom.app ((inverseImage Y R).obj AS(Y,V',M'))).hom.app (op (pre(O)))
            (classicalChartTransportSection X R U hV' t O s))) y =
      t.coefficient (constantAssociatedSectionFunction R Vcl M (WX(O))
        ((valOld).hom.hom.app (op (WX(O)))
          (((E(X)).unitIso.hom.app ((inverseImage X R).obj AS(X,V,M))).hom.app (op O) s)) y') := by
  have hw : (Wcl).V.hom (((A(Y)).map t.toTarget).left x) = (Bcl).hom x :=
    ConcreteCategory.congr_hom (MorphismProperty.Over.w ((A(Y)).map t.toTarget)) x
  let x' := (productOpenPreimageHomeomorph (Bcl) (pre(O))).symm ⟨x, by
    have h1 := (productOpenPreimageHomeomorph (Wcl).V (pre(O)) y).2
    rw [Set.mem_preimage, productOpenPreimageHomeomorph_val, hy] at h1
    rw [Set.mem_preimage, ← hw]
    exact h1⟩
  have hx' : (prod.fst : Bcl ⨯ WY(pre(O)) ⟶ _).left x' = x := by
    rw [← productOpenPreimageHomeomorph_val, Homeomorph.apply_symm_apply]
  have hyx : y = (prod.map ((A(Y)).map t.toTarget) (𝟙 _)).left x' := by
    apply (productOpenPreimageHomeomorph (Wcl).V (pre(O))).injective
    apply Subtype.ext
    rw [productOpenPreimageHomeomorph_val, productOpenPreimageHomeomorph_val, hy]
    have h1 := ConcreteCategory.congr_hom (congrArg (fun a => a.left)
      (prod.map_fst ((A(Y)).map t.toTarget) (𝟙 (WY(pre(O)))))) x'
    change _ = ((prod.map ((A(Y)).map t.toTarget) (𝟙 _) ≫ prod.fst).left x')
    rw [h1]
    change _ = ((A(Y)).map t.toTarget).left ((prod.fst : Bcl ⨯ WY(pre(O)) ⟶ _).left x')
    rw [hx']
  have hy'x : y' = (prod.map (𝟙 (Vcl).V) (k(O))).left
      ((sitePostProductHom (Q) sourceMap (WY(pre(O)))).left x') := by
    apply (productOpenPreimageHomeomorph (Vcl).V O).injective
    apply Subtype.ext
    rw [productOpenPreimageHomeomorph_val, productOpenPreimageHomeomorph_val, hy']
    have h1 := ConcreteCategory.congr_hom (congrArg (fun a => a.left)
      (prod.map_fst (𝟙 (Vcl).V) (k(O)))) ((sitePostProductHom (Q) sourceMap (WY(pre(O)))).left x')
    have h2 := ConcreteCategory.congr_hom (congrArg (fun a => a.left)
      (prod.lift_fst ((Q).map (prod.fst : Bcl ⨯ WY(pre(O)) ⟶ _) ≫ sourceMap)
        ((Q).map (prod.snd : Bcl ⨯ WY(pre(O)) ⟶ _)))) x'
    change _ = ((prod.map (𝟙 (Vcl).V) (k(O)) ≫ prod.fst).left _)
    rw [h1]
    change _ = ((sitePostProductHom (Q) sourceMap (WY(pre(O))) ≫ prod.fst).left x')
    refine Eq.trans ?_ h2.symm
    change _ = (sourceMap).left ((prod.fst : Bcl ⨯ WY(pre(O)) ⟶ _).left x')
    rw [hx', classicalTransportSourceOnCover_left]
    rfl
  rw [hyx, hy'x]
  exact classicalChartTransportSection_value X R U hV hV' t O s x'

end Chart

section General

variable {X Y : Over (Spec (.of ℂ))} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
  (f : Y ⟶ X) [hf : Etale f.left] (R : Type) [CommRing R]
  {G H : Type} [Group G] [Group H]
  {V : Action X.left.Etale G} {V' : Action Y.left.Etale H}
  {M : Action (ModuleCat.{0} R) G} {M' : Action (ModuleCat.{0} R) H}
  (hV : IsFiniteGeometricTorsor X.left V) (hV' : IsFiniteGeometricTorsor Y.left V')
  (t : EtaleTransportDatum (R := R) f.left V V' M M')

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "A(" X ")" => classicalSiteMap X
set_option hygiene false in
local notation "E(" X ")" => opensSheafEquiv (complexPoints X) Mod
set_option hygiene false in
local notation "AS(" X "," V "," M ")" => (etaleAssociatedFunctor (X : Over (Spec (.of ℂ))).left V).obj M
set_option hygiene false in
local notation "Vcl" => ((A(X)).mapAction G).obj V
set_option hygiene false in
local notation "Wcl" => ((A(Y)).mapAction H).obj V'
set_option hygiene false in
local notation "Bcl" => (A(Y)).obj t.cover.V
set_option hygiene false in
local notation "valOld" => (inverseImageAssociatedIso X R V hV).app M
set_option hygiene false in
local notation "valNew" => (inverseImageAssociatedIso Y R V' hV').app M'
set_option hygiene false in
local notation "WX(" O ")" => (opensInclusion (complexPoints X)).obj O
set_option hygiene false in
local notation "WY(" O ")" => (opensInclusion (complexPoints Y)).obj O
set_option hygiene false in
local notation "pre(" O ")" => (Opens.map ((CP).map f)).obj O

/-- Classical pullback of associated sections along an étale morphism of complex
schemes: on a point of the common cover of an étale transport datum over the
preimage of an open, the analytified transport of the ordinary pullback of a
classical section takes the value of the coefficient morphism at the
corresponding point of the source cover. -/
theorem classicalEtalePullback_associated_value (O : Opens (complexPoints X))
    (s : ((inverseImage X R).obj AS(X,V,M)).obj.obj (op O)) (x : (Bcl).left)
    (y : ((Wcl).V ⨯ WY(pre(O))).left) (y' : ((Vcl).V ⨯ WX(O)).left)
    (hy : (prod.fst : (Wcl).V ⨯ WY(pre(O)) ⟶ _).left y = ((A(Y)).map t.toTarget).left x)
    (hy' : (prod.fst : (Vcl).V ⨯ WX(O) ⟶ _).left y' =
      (CP).map (classicalTransportSourceOver f R t) x) :
    constantAssociatedSectionFunction R Wcl M' (WY(pre(O)))
        ((valNew).hom.hom.app (op (WY(pre(O))))
          (((E(Y)).unitIso.hom.app ((inverseImage Y R).obj AS(Y,V',M'))).hom.app (op (pre(O)))
            (((inverseImage Y R).map ((inverseImageIsoRestriction f.left R).hom.app AS(X,V,M) ≫
                t.sheafMap hV')).hom.app (op (pre(O)))
              (((classicalEtalePullbackIso f R).hom.app AS(X,V,M)).hom.app (op (pre(O)))
                (TopCat.Sheaf.pullbackOpenSection ((CP).map f)
                  ((inverseImage X R).obj AS(X,V,M)) O s))))) y =
      t.coefficient (constantAssociatedSectionFunction R Vcl M (WX(O))
        ((valOld).hom.hom.app (op (WX(O)))
          (((E(X)).unitIso.hom.app ((inverseImage X R).obj AS(X,V,M))).hom.app (op O) s)) y') := by
  obtain ⟨Z, z, rfl⟩ := Over.mk_surjective Y
  obtain ⟨g, hg, rfl⟩ := Over.homMk_surjective f
  change (Z ⟶ X.left) at g
  change g ≫ X.hom = z at hg
  subst z
  let U : X.left.Etale := MorphismProperty.Over.mk ⊤ g (show Etale g from hf)
  have hsec := classicalEtalePullbackChart_section X R U hV' t O s
  erw [hsec]
  exact classicalEtalePullbackChart_value X R U hV hV' t O s x y y' hy hy'

end General

end Langlands.Cohomology.ArtinComparison
