import Langlands.Shimura.Coefficients.EtaleInverseImageFrameEvaluation

/-! # Evaluation in a frame along successive inverse images -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage

universe u

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {R : Type u} [CommRing R] {G : Type u} [Group G]
variable {X Z T : Scheme.{u}} (f : Z ⟶ X) (d : T ⟶ Z)
variable (Y : Action X.Etale G) (M : Action (ModuleCat.{u} R) G)

local notation "Mod" => ModuleCat.{u} R
local notation "Const" S:max => constantSheaf (Scheme.smallEtaleTopology S) Mod
local notation "A" => (etaleAssociatedFunctor X Y).obj M
local notation "Yf" => (etaleTorsorPullbackFunctor f G).obj Y
local notation "Ydf" => (etaleTorsorPullbackFunctor (d ≫ f) G).obj Y
local notation "compare" => (inverseImageConstantAssociatedMap f R Y).app M

/-- The comparison to the base-changed cover followed by evaluation in a
projected frame is evaluation in the frame of the composite. -/
theorem inverseImageAssociatedSectionEvaluation_comp_pullback {V : T.Etale}
    (b : V ⟶ (Ydf).V) :
    ((inverseImage d R).map (compare)).hom.app (op V) ≫
        inverseImageAssociatedSectionEvaluation d (Yf) M
          (b ≫ etaleTorsorPullbackCompMap f d Y) =
      ((inverseImageComp R f d).hom.app A).hom.app (op V) ≫
        inverseImageAssociatedSectionEvaluation (d ≫ f) Y M b := by
  have h := inverseImageAssociatedSectionEvaluation_comp f d Y M (MonoidHom.id G)
    (𝟙 (Yf)) (𝟙 M) (b ≫ etaleTorsorPullbackCompMap f d Y) b (by
      change b ≫ etaleTorsorPullbackCompMap f d Y =
        (b ≫ etaleTorsorPullbackCompMap f d Y) ≫ (etaleObjectPullback d).map (𝟙 (Yf).V)
      simp only [CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm)
  have hId : ((Const T).map (Action.Hom.hom (𝟙 M))).hom.app (op V) =
      𝟙 (((Const T).obj M.V).obj.obj (op V)) := by
    change ((Const T).map (𝟙 M.V)).hom.app (op V) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  simpa only [etaleCrossCoverMap_id, Category.comp_id, hId] using h

/-- Project the lift for a composite to the lift over the intermediate scheme,
regarding the chart over the étale last map as a chart on that scheme. -/
def etaleCompositeFrameProjection [Etale d] {V : T.Etale} (b : V ⟶ (Ydf).V) :
    (EtalePullback.siteMap d).obj V ⟶ (Yf).V :=
  (EtalePullback.siteMap d).map (b ≫ etaleTorsorPullbackCompMap f d Y) ≫
    etalePullbackProjection d (Yf).V

/-- If the last base map is étale, evaluation after successive inverse images
can be computed on the chart composed with that map. The lift on this chart
is determined by its first projection to the original covering scheme. -/
theorem inverseImageAssociatedSectionEvaluation_comp_etale [Etale d] {V : T.Etale}
    (b : V ⟶ (Ydf).V)
    (t : (EtalePullback.siteMap d).obj V ⟶ (Yf).V)
    (h : b.left ≫ pullback.fst Y.V.hom (d ≫ f) = t.left ≫ pullback.fst Y.V.hom f) :
    ((inverseImageComp R f d).hom.app A).hom.app (op V) ≫
        inverseImageAssociatedSectionEvaluation (d ≫ f) Y M b =
      ((inverseImageIsoRestriction d R).hom.app ((inverseImage f R).obj A)).hom.app (op V) ≫
        inverseImageAssociatedSectionEvaluation f Y M t ≫
        ((EtalePullback.constantPullbackIso d Mod).hom.app M.V).hom.app (op V) := by
  let p := etaleCompositeFrameProjection f d Y b
  have ht : p = t := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · change ((b.left ≫ ((etaleObjectPullbackComp f d).hom.app Y.V).left) ≫
            pullback.fst (pullback.snd Y.V.hom f) d) ≫
          pullback.fst Y.V.hom f = t.left ≫ pullback.fst Y.V.hom f
      simpa only [Category.assoc, etaleObjectPullbackComp_hom_fst_fst] using h
    · exact (MorphismProperty.Over.w p).trans (MorphismProperty.Over.w t).symm
  rw [← inverseImageAssociatedSectionEvaluation_comp_pullback, inverseImageAssociatedSectionEvaluation_etale]
  change _ ≫ _ ≫ etaleAssociatedSectionEvaluation (Yf) M ((EtalePullback.siteMap d).obj V) p ≫ _ = _
  rw [ht, ← Category.assoc]
  have hn := congrArg (fun k => k.hom.app (op V))
    ((inverseImageIsoRestriction d R).hom.naturality (compare))
  change ((inverseImage d R).map (compare)).hom.app (op V) ≫
      ((inverseImageIsoRestriction d R).hom.app _).hom.app (op V) =
    ((inverseImageIsoRestriction d R).hom.app _).hom.app (op V) ≫
      (compare).hom.app (op ((EtalePullback.siteMap d).obj V)) at hn
  unfold inverseImageAssociatedSectionEvaluation
  simp only [Category.assoc, reassoc_of% hn]

end Langlands.Shimura.Coefficients
