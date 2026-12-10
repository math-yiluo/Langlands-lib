import Langlands.Shimura.Coefficients.EtaleInverseImageFrameEvaluation
import Langlands.Shimura.Coefficients.TrivializationFromSplitting
import Langlands.Geometry.EtaleGeometricCoefficientPullback

/-! # Transport of point sections evaluated in frames -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Geometry
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {X Z T : Scheme.{u}} {R : Type u} [CommRing R] {G : Type u} [Group G]

local notation "Mod" => ModuleCat.{u} R
local notation "C[" X "]" => constantSheaf (Scheme.smallEtaleTopology X) Mod
local notation "B[" p "," Y "]" => (etaleTorsorPullbackFunctor p G).obj Y
local notation "A[" X "," Y "," M "]" => (etaleAssociatedFunctor X Y).obj M
local notation "I[" p "]" => inverseImage p R
local notation "Γ[" X "]" => sections X R
local notation "Top[" X "]" => (⊤_ Scheme.Etale X)

variable (Y : Action X.Etale G) (M : Action Mod G)

/-- Evaluation in a frame commutes with restricting the chart and its frame. -/
@[reassoc]
theorem etaleAssociatedSectionEvaluation_restrict {U V : X.Etale} (k : U ⟶ V)
    (b : V ⟶ Y.V) :
    (A[X,Y,M]).obj.map k.op ≫ etaleAssociatedSectionEvaluation Y M U (k ≫ b) =
      etaleAssociatedSectionEvaluation Y M V b ≫ ((C[X]).obj M.V).obj.map k.op := by
  let F := (C[X]).obj M.V
  let inc := etaleAssociatedInclusion X Y M
  unfold etaleAssociatedSectionEvaluation
  rw [reassoc_of% inc.hom.naturality k.op]
  change inc.hom.app (op V) ≫ F.obj.map (prod.map (𝟙 Y.V) k).op ≫
      F.obj.map (prod.lift (k ≫ b) (𝟙 U)).op =
    (inc.hom.app (op V) ≫ F.obj.map (prod.lift b (𝟙 V)).op) ≫ F.obj.map k.op
  rw [Category.assoc, ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp]
  congr 3
  apply prod.hom_ext <;> simp

/-- Translating the frame evaluates by the same element on the coefficient module. -/
@[reassoc]
theorem etaleAssociatedSectionEvaluation_translate {U : X.Etale} (b : U ⟶ Y.V) (a : G) :
    etaleAssociatedSectionEvaluation Y M U (b ≫ (Y.ρ a).asHom) =
      etaleAssociatedSectionEvaluation Y M U b ≫
        ((C[X]).map (M.ρ a).asHom).hom.app (op U) := by
  let F := ((C[X]).mapAction G).obj M
  let V := Over.mk b
  ext s
  exact invariant_section_graph X.smallEtaleTopology Y F V _
    (fun g => inclusion_section_invariant X.smallEtaleTopology Y F U s g) a

/-- Evaluate global sections of an inverse image in a frame over the terminal chart. -/
def inverseImageAssociatedGlobalEvaluation (p : Z ⟶ X)
    (b : Top[Z] ⟶ ((B[p,Y]).V)) :
    (Γ[Z]).obj ((I[p]).obj (A[X,Y,M])) ⟶
      ((C[Z]).obj M.V).obj.obj (op (Top[Z])) :=
  (sectionsIso Z R).hom.app _ ≫ inverseImageAssociatedSectionEvaluation p Y M b

private theorem sectionsPullback_associatedEvaluation_etale (g : Z ⟶ X) [Etale g]
    (b : Top[X] ⟶ Y.V) (c : Top[Z] ⟶ (B[g,Y]).V)
    (h : (EtalePullback.siteMap g).map c ≫ etalePullbackProjection g Y.V =
      terminal.from ((EtalePullback.siteMap g).obj (Top[Z])) ≫ b) :
    (sectionsPullback g R).app (A[X,Y,M]) ≫ inverseImageAssociatedGlobalEvaluation Y M g c =
      (sectionsIso X R).hom.app (A[X,Y,M]) ≫
        etaleAssociatedSectionEvaluation Y M (Top[X]) b ≫
        (EtalePullback.terminalSectionsMap g Mod).app ((C[X]).obj M.V) ≫
        ((EtalePullback.constantPullbackIso g Mod).hom.app M.V).hom.app (op (Top[Z])) := by
  let e := (inverseImageIsoRestriction g R).hom.app (A[X,Y,M])
  unfold inverseImageAssociatedGlobalEvaluation
  rw [inverseImageAssociatedSectionEvaluation_etale, h]
  let E := (sheafSections Z.smallEtaleTopology Mod).obj (op (Top[Z]))
  change _ ≫ (sectionsIso Z R).hom.app ((I[g]).obj (A[X,Y,M])) ≫
    E.map e ≫ _ = _
  rw [← reassoc_of% (sectionsIso Z R).hom.naturality e, sectionsPullback_restriction_assoc]
  simp only [EtalePullback.sectionsMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  exact congrArg ((sectionsIso X R).hom.app (A[X,Y,M]) ≫ ·)
    (etaleAssociatedSectionEvaluation_restrict_assoc Y M (terminal.from _) b
      (((EtalePullback.constantPullbackIso g Mod).hom.app M.V).hom.app (op (Top[Z]))))

variable (p : Z ⟶ X) {q : T ⟶ X} (g : T ⟶ Z) [Etale g] (h : g ≫ p = q)
variable (b : Top[Z] ⟶ (B[p,Y]).V) (c : Top[T] ⟶ (B[q,Y]).V)

/-- Pullback of associated point sections commutes with evaluation when the
new frame projects to the original frame along the map of point sources. -/
@[reassoc]
theorem inverseImageAssociatedGlobalEvaluation_pullback
    (hc : c.left ≫ pullback.fst Y.V.hom q =
      (terminal.from ((EtalePullback.siteMap g).obj (Top[T]))).left ≫
        b.left ≫ pullback.fst Y.V.hom p) :
    sectionsPullbackWithCoefficients g R ((projectionInverseImageIso R p q g h).hom.app
        (A[X,Y,M])) ≫ inverseImageAssociatedGlobalEvaluation Y M q c =
      inverseImageAssociatedGlobalEvaluation Y M p b ≫
        (EtalePullback.terminalSectionsMap g Mod).app ((C[Z]).obj M.V) ≫
        ((EtalePullback.constantPullbackIso g Mod).hom.app M.V).hom.app (op (Top[T])) := by
  subst q
  let δ : (EtalePullback.siteMap g).obj (Top[T]) ⟶ Top[Z] := terminal.from _
  let d := c ≫ etaleTorsorPullbackCompMap p g Y
  have hd : (EtalePullback.siteMap g).map d ≫ etalePullbackProjection g (B[p,Y]).V = δ ≫ b := by
    apply MorphismProperty.Over.Hom.ext
    change d.left ≫ pullback.fst (pullback.snd Y.V.hom p) g = δ.left ≫ b.left
    apply pullback.hom_ext
    · change (c.left ≫ ((etaleObjectPullbackComp p g).hom.app Y.V).left) ≫
          pullback.fst (pullback.snd Y.V.hom p) g ≫ pullback.fst Y.V.hom p = _
      simpa only [Category.assoc, etaleObjectPullbackComp_hom_fst_fst] using hc
    · change ((c.left ≫ ((etaleObjectPullbackComp p g).hom.app Y.V).left) ≫
          pullback.fst (pullback.snd Y.V.hom p) g) ≫ pullback.snd Y.V.hom p =
        (δ.left ≫ b.left) ≫ pullback.snd Y.V.hom p
      simp only [Category.assoc, etaleObjectPullbackComp_hom_fst_snd]
      rw [← Category.assoc c.left,
        show c.left ≫ pullback.snd Y.V.hom (g ≫ p) = (Top[T]).hom from c.w,
        ← Category.assoc δ.left]
      exact (δ ≫ b).w.symm
  let A := A[X,Y,M]
  let κ := (inverseImageConstantAssociatedMap p R Y).app M
  let e := (inverseImageComp R p g).hom.app A
  have hcomp : ((I[g]).map κ).hom.app (op (Top[T])) ≫
      inverseImageAssociatedSectionEvaluation g (B[p,Y]) M d =
    e.hom.app (op (Top[T])) ≫ inverseImageAssociatedSectionEvaluation (g ≫ p) Y M c := by
    have hcd : c ≫ etaleTorsorPullbackCompMap p g Y =
        d ≫ (etaleObjectPullback g).map (Action.Hom.hom (𝟙 (B[p,Y]))) := by
      let d' : Top[T] ⟶ (etaleObjectPullback g).obj (B[p,Y]).V := d
      change d' = d' ≫ (etaleObjectPullback g).map (𝟙 (B[p,Y]).V)
      rw [(etaleObjectPullback g).map_id, Category.comp_id]
    have hId : ((C[T]).map (Action.Hom.hom (𝟙 M))).hom.app (op (Top[T])) =
        𝟙 (((C[T]).obj M.V).obj.obj (op (Top[T]))) := by
      exact ((C[T]) ⋙ (sheafSections T.smallEtaleTopology Mod).obj (op (Top[T]))).map_id M.V
    simpa only [etaleCrossCoverMap_id, Category.comp_id, hId] using
      inverseImageAssociatedSectionEvaluation_comp p g Y M (MonoidHom.id G)
        (𝟙 (B[p,Y])) (𝟙 M) d c hcd
  unfold sectionsPullbackWithCoefficients inverseImageAssociatedGlobalEvaluation
  simp only [projectionInverseImageIso, Iso.trans_hom, inverseImageCongr_refl,
    Iso.refl_hom, Category.comp_id, Category.assoc]
  change (sectionsPullback g R).app ((I[p]).obj A) ≫ (Γ[T]).map e ≫
      (sectionsIso T R).hom.app _ ≫ inverseImageAssociatedSectionEvaluation (g ≫ p) Y M c = _
  rw [reassoc_of% (sectionsIso T R).hom.naturality e]
  change _ ≫ _ ≫ e.hom.app (op (Top[T])) ≫ _ = _
  rw [← hcomp]
  have hn := (sectionsIso T R).hom.naturality ((I[g]).map κ)
  change _ ≫ _ ≫ ((sheafSections T.smallEtaleTopology Mod).obj (op (Top[T]))).map
    ((I[g]).map κ) ≫ _ = _
  rw [← reassoc_of% hn]
  have hnκ := (sectionsPullback g R).naturality κ
  dsimp only [Functor.comp_map] at hnκ
  rw [← reassoc_of% hnκ]
  have he := sectionsPullback_associatedEvaluation_etale (B[p,Y]) M g b d hd
  unfold inverseImageAssociatedGlobalEvaluation at he
  rw [he, reassoc_of% (sectionsIso Z R).hom.naturality κ]
  rfl

end Langlands.Shimura.Coefficients
