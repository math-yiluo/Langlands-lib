import Langlands.Shimura.Coefficients.EtaleInverseImageAssociatedCoherence
import Langlands.Shimura.Coefficients.EtaleAssociatedTransportEvaluation
import Langlands.Shimura.Coefficients.EtaleTorsorPullbackCoherence

/-! # Evaluation in frames after successive inverse images -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {R : Type u} [CommRing R] {G H : Type u} [Group G] [Group H]

local notation "Mod" => ModuleCat.{u} R
local notation "Const" X:max => constantSheaf (Scheme.smallEtaleTopology X) Mod
local notation "assocSheaf" X:max Y:max M:max => (etaleAssociatedFunctor X Y).obj M
local notation "baseChange" f:max G:max Y:max => (etaleTorsorPullbackFunctor f G).obj Y

section SectionEvaluation

variable {X : Scheme.{u}} {Y : Action X.Etale G} {S : Action X.Etale H}
variable {M M' : Action Mod G} {N : Action Mod H}

/-- Evaluating the cross-cover map at a lift into the target frame gives
evaluation in its source lift followed by the coefficient map. -/
@[reassoc]
theorem etaleCrossCoverMap_sectionEvaluation (φ : H →* G)
    (a : S ⟶ (Action.res X.Etale φ).obj Y)
    (c : (Action.res Mod φ).obj M ⟶ N) {V : X.Etale} (b : V ⟶ S.V) :
    (etaleCrossCoverMap X φ a c).hom.app (op V) ≫
        etaleAssociatedSectionEvaluation S N V b =
      etaleAssociatedSectionEvaluation Y M V (b ≫ a.hom) ≫
        ((Const X).map c.hom).hom.app (op V) := by
  let F := (Const X).obj M.V
  let E := (Const X).obj N.V
  let γ : F ⟶ E := (Const X).map c.hom
  let graph := prod.lift b (𝟙 V)
  have h := congrArg (fun t => t.hom.app (op V))
    (etaleCrossCoverMap_inclusion φ a a.hom rfl c c.hom rfl)
  change (etaleCrossCoverMap X φ a c).hom.app (op V) ≫
      (etaleAssociatedInclusion X S N).hom.app (op V) =
    (etaleAssociatedInclusion X Y M).hom.app (op V) ≫
      F.obj.map (prod.map a.hom (𝟙 V)).op ≫ γ.hom.app (op (S.V ⨯ V)) at h
  unfold etaleAssociatedSectionEvaluation
  rw [← Category.assoc, h]
  change (_ ≫ _ ≫ γ.hom.app (op (S.V ⨯ V))) ≫ E.obj.map graph.op = _
  simp only [Category.assoc]
  rw [← γ.hom.naturality graph.op, ← F.obj.map_comp_assoc, ← op_comp]
  simp [graph]
  rfl

/-- Evaluation in a fixed frame is natural in the coefficient action. -/
@[reassoc]
theorem etaleAssociatedSectionEvaluation_natural (c : M ⟶ M')
    {V : X.Etale} (b : V ⟶ Y.V) :
    ((etaleAssociatedFunctor X Y).map c).hom.app (op V) ≫
        etaleAssociatedSectionEvaluation Y M' V b =
      etaleAssociatedSectionEvaluation Y M V b ≫
        ((Const X).map c.hom).hom.app (op V) := by
  have h := congrArg (fun t => t.hom.app (op V)) (etaleAssociatedInclusion_natural X Y c)
  change ((etaleAssociatedFunctor X Y).map c).hom.app (op V) ≫
      (etaleAssociatedInclusion X Y M').hom.app (op V) =
    (etaleAssociatedInclusion X Y M).hom.app (op V) ≫
      ((Const X).map c.hom).hom.app (op (Y.V ⨯ V)) at h
  unfold etaleAssociatedSectionEvaluation
  rw [← Category.assoc, h, Category.assoc, ← ((Const X).map c.hom).hom.naturality,
    ← Category.assoc]

end SectionEvaluation

variable {X Z T : Scheme.{u}} (f : Z ⟶ X) (d : T ⟶ Z)
variable (Y : Action X.Etale G) (M : Action Mod G)

/-- Evaluate an inverse image of the associated sheaf in a lift into the
base-changed cover. -/
def inverseImageAssociatedSectionEvaluation {V : Z.Etale}
    (b : V ⟶ (etaleObjectPullback f).obj Y.V) :
    ((inverseImage f R).obj (assocSheaf X Y M)).obj.obj (op V) ⟶
      ((Const Z).obj M.V).obj.obj (op V) :=
  ((inverseImageConstantAssociatedMap f R Y).app M).hom.app (op V) ≫
    etaleAssociatedSectionEvaluation (baseChange f G Y) M V b

/-- Evaluation of inverse images in a fixed frame commutes with the map of
coefficient actions. -/
@[reassoc]
theorem inverseImageAssociatedSectionEvaluation_natural {M' : Action Mod G}
    (c : M ⟶ M') {V : Z.Etale} (b : V ⟶ (baseChange f G Y).V) :
    ((inverseImage f R).map ((etaleAssociatedFunctor X Y).map c)).hom.app (op V) ≫
        inverseImageAssociatedSectionEvaluation f Y M' b =
      inverseImageAssociatedSectionEvaluation f Y M b ≫
        ((Const Z).map c.hom).hom.app (op V) := by
  have h := congrArg (fun t => t.hom.app (op V))
    ((inverseImageConstantAssociatedMap f R Y).naturality c)
  change ((inverseImage f R).map ((etaleAssociatedFunctor X Y).map c)).hom.app (op V) ≫
      ((inverseImageConstantAssociatedMap f R Y).app M').hom.app (op V) =
    ((inverseImageConstantAssociatedMap f R Y).app M).hom.app (op V) ≫
      ((etaleAssociatedFunctor Z (baseChange f G Y)).map c).hom.app (op V) at h
  unfold inverseImageAssociatedSectionEvaluation
  rw [← Category.assoc, h, Category.assoc, etaleAssociatedSectionEvaluation_natural,
    ← Category.assoc]

/-- Along an étale map, the inverse-image evaluation is the section
evaluation on the projected lift, with the canonical restriction comparisons. -/
theorem inverseImageAssociatedSectionEvaluation_etale [Etale f] {V : Z.Etale}
    (b : V ⟶ (etaleObjectPullback f).obj Y.V) :
    inverseImageAssociatedSectionEvaluation f Y M b =
      ((inverseImageIsoRestriction f R).hom.app (assocSheaf X Y M)).hom.app (op V) ≫
        etaleAssociatedSectionEvaluation Y M ((EtalePullback.siteMap f).obj V)
          ((EtalePullback.siteMap f).map b ≫ etalePullbackProjection f Y.V) ≫
        ((EtalePullback.constantPullbackIso f Mod).hom.app M.V).hom.app (op V) := by
  unfold inverseImageAssociatedSectionEvaluation
  rw [inverseImageConstantAssociatedMap_etale]
  change (_ ≫ ((etaleConstantAssociatedPullback f R Y).hom.app M).hom.app (op V)) ≫ _ = _
  rw [Category.assoc, etaleConstantAssociatedPullback_sectionEvaluation]

variable {S : Action Z.Etale H} (φ : H →* G)
variable (a : S ⟶ (Action.res Z.Etale φ).obj (baseChange f G Y))
variable {N : Action Mod H} (c : (Action.res Mod φ).obj M ⟶ N)

/-- The change of frame before a second inverse image acts on its chart
by the composite lift. The evaluated coefficient map is the original module map. -/
@[reassoc]
theorem inverseImageAssociatedSectionEvaluation_comp {V : T.Etale}
    (b : V ⟶ (baseChange d H S).V)
    (l : V ⟶ (baseChange (d ≫ f) G Y).V)
    (hl : l ≫ etaleTorsorPullbackCompMap f d Y = b ≫ (etaleObjectPullback d).map a.hom) :
    ((inverseImage d R).map
        ((inverseImageConstantAssociatedMap f R Y).app M ≫
          etaleCrossCoverMap Z φ a c)).hom.app (op V) ≫
      inverseImageAssociatedSectionEvaluation d S N b =
      ((inverseImageComp R f d).hom.app (assocSheaf X Y M)).hom.app (op V) ≫
        inverseImageAssociatedSectionEvaluation (d ≫ f) Y M l ≫
        ((Const T).map c.hom).hom.app (op V) := by
  let a' : baseChange d H S ⟶
      (Action.res T.Etale φ).obj (baseChange d G (baseChange f G Y)) :=
    (etaleTorsorPullbackFunctor d H).map a
  have hcover :
      (inverseImage d R).map
          ((inverseImageConstantAssociatedMap f R Y).app M ≫ etaleCrossCoverMap Z φ a c) ≫
        (inverseImageConstantAssociatedMap d R S).app N =
      (inverseImage d R).map ((inverseImageConstantAssociatedMap f R Y).app M) ≫
        (inverseImageConstantAssociatedMap d R (baseChange f G Y)).app M ≫
        etaleCrossCoverMap T φ a' c := by
    rw [Functor.map_comp, Category.assoc, inverseImageConstantAssociatedMap_crossCover]
  have hc := congrArg (fun t => t.hom.app (op V)) hcover
  change ((inverseImage d R).map
        ((inverseImageConstantAssociatedMap f R Y).app M ≫ etaleCrossCoverMap Z φ a c)).hom.app
        (op V) ≫ ((inverseImageConstantAssociatedMap d R S).app N).hom.app (op V) =
      ((inverseImage d R).map ((inverseImageConstantAssociatedMap f R Y).app M)).hom.app (op V) ≫
        ((inverseImageConstantAssociatedMap d R (baseChange f G Y)).app M).hom.app (op V) ≫
        (etaleCrossCoverMap T φ a' c).hom.app (op V) at hc
  let b' : baseChange (d ≫ f) G Y ⟶
      (Action.res T.Etale (MonoidHom.id G)).obj (baseChange d G (baseChange f G Y)) :=
    (etaleTorsorPullbackComp f G d).hom.app Y
  have ht := congrArg (fun t => t.hom.app (op V))
    (inverseImageConstantAssociatedMap_comp f R Y M d)
  change ((inverseImageComp R f d).hom.app (assocSheaf X Y M)).hom.app (op V) ≫
      ((inverseImageConstantAssociatedMap (d ≫ f) R Y).app M).hom.app (op V) =
    ((inverseImage d R).map ((inverseImageConstantAssociatedMap f R Y).app M)).hom.app (op V) ≫
      ((inverseImageConstantAssociatedMap d R (baseChange f G Y)).app M).hom.app (op V) ≫
      (etaleCrossCoverMap T (MonoidHom.id G) b' (𝟙 M)).hom.app (op V) at ht
  unfold inverseImageAssociatedSectionEvaluation
  rw [← Category.assoc, hc]
  simp only [Category.assoc]
  rw [etaleCrossCoverMap_sectionEvaluation, reassoc_of% ht]
  have he := etaleCrossCoverMap_sectionEvaluation (MonoidHom.id G) b' (𝟙 M) l
  have hId : ((Const T).map (Action.Hom.hom (𝟙 M))).hom.app (op V) =
      𝟙 (((Const T).obj M.V).obj.obj (op V)) := by
    change ((Const T).map (𝟙 M.V)).hom.app (op V) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hId, Category.comp_id] at he
  rw [reassoc_of% he]
  rw [show b ≫ a'.hom = l ≫ b'.hom from hl.symm]

end Langlands.Shimura.Coefficients
