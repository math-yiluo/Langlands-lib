import Langlands.Shimura.Coefficients.EtaleScalarProjectionPasting
import Langlands.Shimura.Coefficients.EtaleFrameEvaluationComposition

/-! # Evaluation of scalar projections in successive inverse images -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry CategoryTheory Opposite
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleCohomologyAction

universe u

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {R : Type u} [CommRing R] {G H : Type u} [Group G] [Group H]
variable {X Z T : Scheme.{u}} (f : Z ⟶ X)
variable {Y : Action X.Etale G} {V : Action X.Etale H}
variable {M : Action (ModuleCat.{u} R) G} {N : Action (ModuleCat.{u} R) H}

/-- Inverse image of a cross-cover map evaluates in the image of the
frame lift via the underlying coefficient map. -/
@[reassoc]
theorem inverseImageCrossCoverMap_sectionEvaluation (ψ : H →* G)
    (a : V ⟶ (Action.res X.Etale ψ).obj Y)
    (c : (Action.res (ModuleCat.{u} R) ψ).obj M ⟶ N)
    {Q : Z.Etale} (b : Q ⟶ (etaleObjectPullback f).obj V.V) :
    ((inverseImage f R).map (etaleCrossCoverMap X ψ a c)).hom.app (op Q) ≫
        inverseImageAssociatedSectionEvaluation f V N b =
      inverseImageAssociatedSectionEvaluation f Y M
          (b ≫ (etaleObjectPullback f).map a.hom) ≫
        ((constantSheaf Z.smallEtaleTopology (ModuleCat.{u} R)).map c.hom).hom.app (op Q) := by
  let V' := (etaleTorsorPullbackFunctor f H).obj V
  let Y' := (etaleTorsorPullbackFunctor f G).obj Y
  let a' : V' ⟶ (Action.res Z.Etale ψ).obj Y' := (etaleTorsorPullbackFunctor f H).map a
  let b' : Q ⟶ V'.V := b
  have h := congrArg (fun k => k.hom.app (op Q))
    (inverseImageConstantAssociatedMap_crossCover f R Y ψ a c)
  change ((inverseImage f R).map (etaleCrossCoverMap X ψ a c)).hom.app (op Q) ≫
      ((inverseImageConstantAssociatedMap f R V).app N).hom.app (op Q) =
    ((inverseImageConstantAssociatedMap f R Y).app M).hom.app (op Q) ≫
      (etaleCrossCoverMap Z ψ a' c).hom.app (op Q) at h
  unfold inverseImageAssociatedSectionEvaluation
  change _ ≫ (_ ≫ etaleAssociatedSectionEvaluation V' N Q b') =
    (_ ≫ etaleAssociatedSectionEvaluation Y' M Q (b' ≫ a'.hom)) ≫ _
  rw [← Category.assoc, h]
  simp only [Category.assoc, etaleCrossCoverMap_sectionEvaluation]

variable (d : T ⟶ Z) (Y) (M)

/-- Evaluate two successive inverse images at a lift to the covering
scheme pulled back along the composite. -/
def inverseImageTwoStepSectionEvaluation {Q : T.Etale}
    (b : Q ⟶ (etaleObjectPullback (d ≫ f)).obj Y.V) :
    ((inverseImage d R).obj ((inverseImage f R).obj ((etaleAssociatedFunctor X Y).obj M))).obj.obj
        (op Q) ⟶
      ((constantSheaf T.smallEtaleTopology (ModuleCat.{u} R)).obj M.V).obj.obj (op Q) :=
  ((inverseImageComp R f d).hom.app ((etaleAssociatedFunctor X Y).obj M)).hom.app (op Q) ≫
    inverseImageAssociatedSectionEvaluation (d ≫ f) Y M b

variable {S : Type u} [CommRing S] (φ : R →+* S) [Etale f] [Etale d]
variable (ψ : G →* H) (a : Y ⟶ (Action.res X.Etale ψ).obj V)
variable (L : Action (ModuleCat.{u} S) H)
variable (q : ((ModuleCat.extendScalars.{u, u, u} φ).mapAction G).obj M ⟶
  (Action.res (ModuleCat.{u} S) ψ).obj L)

local notation "A" => (etaleAssociatedFunctor X Y).obj M
local notation "B" => (etaleAssociatedFunctor X V).obj L
local notation "rev" => etaleCrossCoverMap X ψ a (𝟙 ((Action.res (ModuleCat.{u} S) ψ).obj L))
local notation "res" => ModuleCat.restrictScalars.{u} φ
local notation "γ" => constantRestrictScalarsIso T.smallEtaleTopology φ
local notation "η" => sheafExtensionUnit φ T
local notation "I[" f "]" => inverseImage f R
local notation "J[" f "]" => inverseImage f S
local notation "E" => sheafExtendScalars φ T

/-- An extended coefficient map specified on a finer cover evaluates on
the projected frame by the adjoint coefficient map. -/
theorem inverseImageScalarProjectionTwoStep_sectionEvaluation
    (p : (sheafExtendScalars φ X).obj (A) ⟶ B)
    (hp : p ≫ rev = (constantAssociatedExtendScalarsComparison φ X Y).app M ≫
      (etaleAssociatedFunctor X Y).map q)
    {Q : T.Etale} (b : Q ⟶ (etaleObjectPullback (d ≫ f)).obj Y.V) :
    ((η).app (I[d].obj (I[f].obj (A)))).hom.app (op Q) ≫
        (res).map ((inverseImageScalarProjectionTwoStep φ f d p).hom.app (op Q)) ≫
        (res).map (inverseImageTwoStepSectionEvaluation f V L d
          (b ≫ (etaleObjectPullback (d ≫ f)).map a.hom)) ≫
        ((γ).hom.app L.V).hom.app (op Q) =
      inverseImageTwoStepSectionEvaluation f Y M d b ≫
        ((constantSheaf T.smallEtaleTopology (ModuleCat.{u} R)).map
          ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ).homEquiv M.V L.V q.hom)).hom.app
            (op Q) := by
  let c := d ≫ f
  let e := (inverseImageComp R f d).hom.app (A)
  let e' := (inverseImageComp S f d).hom.app (B)
  let W := (Action.res (ModuleCat.{u} S) ψ).obj L
  let l := b ≫ (etaleObjectPullback c).map a.hom
  have hs := congrArg (fun k => k.hom.app (op Q))
    (inverseImageScalarProjection_comp φ f p d)
  change (inverseImageScalarProjectionTwoStep φ f d p).hom.app (op Q) ≫
      e'.hom.app (op Q) =
    ((E).map e).hom.app (op Q) ≫ (inverseImageScalarProjection φ c p).hom.app (op Q) at hs
  have hu := congrArg (fun k => k.hom.app (op Q)) ((η).naturality e)
  change e.hom.app (op Q) ≫ ((η).app (I[c].obj (A))).hom.app (op Q) =
    ((η).app (I[d].obj (I[f].obj (A)))).hom.app (op Q) ≫
      (res).map (((E).map e).hom.app (op Q)) at hu
  have hf : (J[c].map (rev)).hom.app (op Q) ≫ inverseImageAssociatedSectionEvaluation c Y W b =
      inverseImageAssociatedSectionEvaluation c V L l := by
    have h := inverseImageCrossCoverMap_sectionEvaluation c ψ a (𝟙 W) b
    change (J[c].map (rev)).hom.app (op Q) ≫ inverseImageAssociatedSectionEvaluation c Y W b =
      inverseImageAssociatedSectionEvaluation c V L l ≫
        ((constantSheaf T.smallEtaleTopology (ModuleCat.{u} S)).map (𝟙 L.V)).hom.app
          (op Q) at h
    have hid : ((constantSheaf T.smallEtaleTopology (ModuleCat.{u} S)).map
        (𝟙 L.V)).hom.app (op Q) = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [hid, Category.comp_id] at h
    exact h
  unfold inverseImageTwoStepSectionEvaluation
  change _ ≫ (res).map _ ≫ (res).map (e'.hom.app (op Q) ≫
    inverseImageAssociatedSectionEvaluation c V L l) ≫ _ = _
  rw [(res).map_comp_assoc, ← (res).map_comp_assoc, hs, (res).map_comp_assoc,
    reassoc_of% hu.symm]
  rw [← hf]
  rw [(res).map_comp_assoc, ← (res).map_comp_assoc]
  change e.hom.app (op Q) ≫ _ ≫
    (res).map ((inverseImageScalarProjection φ c p ≫ J[c].map (rev)).hom.app (op Q)) ≫ _ = _
  rw [← inverseImageScalarProjection_postcomp φ c p (rev), hp]
  simp only [Category.assoc]
  exact congrArg (e.hom.app (op Q) ≫ ·)
    (inverseImageScalarProjection_sectionEvaluation φ c Y M q b)

end Langlands.Shimura.Coefficients
