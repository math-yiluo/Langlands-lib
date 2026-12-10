import Langlands.Shimura.Coefficients.EtaleInverseImageFrameEvaluation

/-! # Evaluation in frames on a composite pullback cover -/

noncomputable section

universe u

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open Opposite
open Langlands.Geometry.EtaleInverseImage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option hygiene false

variable {R : Type u} [CommRing R] {G : Type u} [Group G]

local notation "Mod" => ModuleCat.{u} R
local notation "I[" f "]" => inverseImage f R
local notation "B[" f "," Y "]" => (etaleTorsorPullbackFunctor f G).obj Y
local notation "κ[" f "," Y "]" => (inverseImageConstantAssociatedMap f R Y).app M
local notation "Const" S:max => constantSheaf (Scheme.smallEtaleTopology S) Mod

section CoverIso

variable {X T : Scheme.{u}} (d : T ⟶ X) {Y Y' : Action X.Etale G}
  (M : Action Mod G) (a : Y' ≅ Y)

/-- Evaluation after an equivariant change of cover is evaluation at the
image of the frame on the original cover. -/
@[reassoc]
theorem inverseImageAssociatedSectionEvaluation_coverIso {Q : T.Etale}
    (b : Q ⟶ (B[d,Y']).V) :
    ((I[d]).map (etaleAssociatedCoverIso R M a).hom).hom.app (op Q) ≫
        inverseImageAssociatedSectionEvaluation d Y' M b =
      inverseImageAssociatedSectionEvaluation d Y M
        (b ≫ (etaleObjectPullback d).map a.hom.hom) := by
  let a' := (etaleTorsorPullbackFunctor d G).map a.hom
  have hn := congrArg (fun t => t.hom.app (op Q))
    (inverseImageConstantAssociatedMap_crossCover d R Y (MonoidHom.id G) a.hom (𝟙 M))
  change ((I[d]).map (etaleAssociatedCoverIso R M a).hom).hom.app (op Q) ≫
    (κ[d,Y']).hom.app (op Q) =
      (κ[d,Y]).hom.app (op Q) ≫ (etaleCrossCoverMap T (MonoidHom.id G) a' (𝟙 M)).hom.app (op Q)
    at hn
  unfold inverseImageAssociatedSectionEvaluation
  rw [← Category.assoc, hn, Category.assoc, etaleCrossCoverMap_sectionEvaluation]
  have hId : ((Const T).map (Action.Hom.hom (𝟙 M))).hom.app (op Q) =
      𝟙 (((Const T).obj M.V).obj.obj (op Q)) := by
    change ((Const T).map (𝟙 M.V)).hom.app (op Q) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hId, Category.comp_id]
  rfl

end CoverIso

variable {X Z S T : Scheme.{u}} (f : Z ⟶ X) (J : S ⟶ Z)
  {j : S ⟶ X} (h : J ≫ f = j)
  (Y : Action X.Etale G) (M : Action Mod G)

local notation "A" => (etaleAssociatedFunctor X Y).obj M
local notation "E" => (projectionInverseImageIso R f j J h).app A
local notation "coverIso" => (etaleObjectPullbackCongr h.symm).app Y.V ≪≫
  (etaleObjectPullbackComp f J).app Y.V

/-- Compare the direct inverse image with the inverse image of the associated
sheaf on the intermediate base. -/
def associatedInverseImageProjectionComparison :
    (I[j]).obj A ⟶ (I[J]).obj ((etaleAssociatedFunctor Z (B[f,Y])).obj M) :=
  (E).inv ≫ (I[J]).map κ[f,Y]

variable (d : T ⟶ S)

/-- The two descriptions of a composite pullback give the same evaluation
in a frame and its image under the cover comparison. -/
theorem inverseImageAssociatedSectionEvaluation_compositeCover {Q : T.Etale}
    (b : Q ⟶ (B[d,B[j,Y]]).V) :
    ((I[d]).map
        (associatedInverseImageProjectionComparison f J h Y M ≫ κ[J,B[f,Y]])).hom.app (op Q) ≫
        inverseImageAssociatedSectionEvaluation d (B[J,B[f,Y]]) M
          (b ≫ (etaleObjectPullback d).map (coverIso).hom) =
      ((I[d]).map κ[j,Y]).hom.app (op Q) ≫ inverseImageAssociatedSectionEvaluation d (B[j,Y]) M b := by
  subst j
  let c := (etaleTorsorPullbackComp f G J).app Y
  let cA := etaleAssociatedCoverIso R M c
  let e := (inverseImageComp R f J).app A
  have hcomp : e.hom ≫ κ[J ≫ f,Y] = (I[J]).map κ[f,Y] ≫ κ[J,B[f,Y]] ≫ cA.hom :=
    inverseImageConstantAssociatedMap_comp f R Y M J
  have he : ((projectionInverseImageIso R f (J ≫ f) J rfl).app A).inv = e.inv := by
    rw [projectionInverseImageIso, inverseImageCongr_refl]
    exact Category.id_comp _
  have hcmp : associatedInverseImageProjectionComparison f J rfl Y M ≫
      κ[J,B[f,Y]] = κ[J ≫ f,Y] ≫ cA.inv := by
    rw [associatedInverseImageProjectionComparison, he]
    apply (cancel_mono cA.hom).mp
    simp only [Category.assoc, ← hcomp, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hcmp, CategoryTheory.Functor.map_comp]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  have hid : (etaleObjectPullbackCongr (rfl : J ≫ f = J ≫ f)).hom.app Y.V = 𝟙 _ := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext <;>
      simp only [etaleObjectPullbackCongr_hom_fst, etaleObjectPullbackCongr_hom_snd] <;>
      exact (Category.id_comp _).symm
  have hcover : ((etaleObjectPullbackCongr (rfl : J ≫ f = J ≫ f)).app Y.V ≪≫
      (etaleObjectPullbackComp f J).app Y.V).hom = c.hom.hom := by
    change (etaleObjectPullbackCongr (rfl : J ≫ f = J ≫ f)).hom.app Y.V ≫ c.hom.hom = c.hom.hom
    rw [hid, Category.id_comp]
  have hframe : (b ≫ (etaleObjectPullback d).map c.hom.hom) ≫
      (etaleObjectPullback d).map c.inv.hom = b := by
    have hcancel := congrArg Action.Hom.hom c.hom_inv_id
    change c.hom.hom ≫ c.inv.hom = 𝟙 _ at hcancel
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hcancel, CategoryTheory.Functor.map_id]
    exact Category.comp_id b
  rw [hcover]
  have hev := inverseImageAssociatedSectionEvaluation_coverIso d M c.symm
    (b ≫ (etaleObjectPullback d).map c.hom.hom)
  exact congrArg (fun z => ((I[d]).map κ[J ≫ f,Y]).hom.app (op Q) ≫ z)
    (hev.trans (congrArg (inverseImageAssociatedSectionEvaluation d (B[J ≫ f,Y]) M) hframe))

end Langlands.Shimura.Coefficients
