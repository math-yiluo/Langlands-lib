import Langlands.Shimura.Coefficients.EtaleTransportBaseChange

/-! # Transport under isomorphisms of the endpoint covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry.EtaleInverseImage

universe u

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients.EtaleTransportDatum

variable {X Z : Scheme.{u}} {f : Z ⟶ X} {G H : Type u} [Group G] [Group H]
  {R : Type u} [CommRing R]
  {Y U : Action X.Etale G} {Y' U' : Action Z.Etale H}
  {M : Action (ModuleCat.{u} R) G} {M' : Action (ModuleCat.{u} R) H}
  (t : EtaleTransportDatum (R := R) f Y Y' M M') (e : U ≅ Y) (e' : U' ≅ Y')

set_option hygiene false in
local notation "P" => etaleTorsorPullbackFunctor f G

/-- Isomorphisms of the endpoint covers change the maps from the common
cover by the inverse identifications, with the same coefficient map. -/
def changeEndpointCovers : EtaleTransportDatum (R := R) f U U' M M' where
  group := t.group
  toSourceGroup := t.toSourceGroup
  toTargetGroup := t.toTargetGroup
  cover := t.cover
  isFiniteGeometricTorsor := t.isFiniteGeometricTorsor
  toSource := t.toSource ≫ ((P).map e.inv).hom
  toSource_comm h := by
    rw [← Category.assoc, t.toSource_comm, Category.assoc,
      ((P).map e.inv).comm (t.toSourceGroup h)]
    exact (Category.assoc _ _ _).symm
  toTarget := t.toTarget ≫ e'.inv.hom
  toTarget_comm h := by
    rw [← Category.assoc, t.toTarget_comm, Category.assoc, e'.inv.comm (t.toTargetGroup h)]
    exact (Category.assoc _ _ _).symm
  coefficient := t.coefficient
  coefficient_comm := t.coefficient_comm

variable [Etale f]

set_option hygiene false in
local notation "I" => inverseImage f R
set_option hygiene false in
local notation "t'" => t.changeEndpointCovers e e'
set_option hygiene false in
local notation "A(" Y ")" => (etaleAssociatedFunctor X Y).obj M
set_option hygiene false in
local notation "r(" Y ")" => (inverseImageIsoRestriction f R).hom.app A(Y)
set_option hygiene false in
local notation "Csrc(" d ")" => etaleCrossCoverMap Z (d).toSourceGroup (d).toSourceHom (d).coefficientHom
set_option hygiene false in
local notation "Ctgt(" d ")" => etaleCrossCoverMap Z (d).toTargetGroup (d).toTargetHom
  (𝟙 ((Action.res (ModuleCat.{u} R) (d).toTargetGroup).obj M'))

/-- Changing the endpoint covers conjugates the transport by the associated
cover isomorphisms. -/
@[reassoc]
theorem changeEndpointCovers_sheafMap (hY' : IsFiniteGeometricTorsor Z Y')
    (hU' : IsFiniteGeometricTorsor Z U') :
    (I).map (etaleAssociatedCoverIso R M e).hom ≫ r(U) ≫ (t').sheafMap hU' =
      r(Y) ≫ t.sheafMap hY' ≫ (etaleAssociatedCoverIso R M' e').hom := by
  have : IsIso Ctgt((t')) := (t').isIso_targetComparison hU'
  have hs : (etaleAssociatedCoverIso R M ((P).mapIso e)).hom ≫ Csrc((t')) = Csrc(t) := by
    change etaleCrossCoverMap Z (Y := (P).obj Y) (Z := (P).obj U)
        (MonoidHom.id G) ((P).map e.hom) (𝟙 M) ≫ Csrc((t')) = _
    rw [etaleCrossCoverMap_comp]
    have he : ((P).map e.inv).hom ≫ ((P).map e.hom).hom = 𝟙 _ := by
      change (((P).map e.inv ≫ (P).map e.hom)).hom = _
      rw [← Functor.map_comp, e.inv_hom_id, (P).map_id]
      rfl
    have hcover : (t').toSourceHom ≫ (Action.res Z.Etale t.toSourceGroup).map ((P).map e.hom) =
        t.toSourceHom := by
      apply Action.Hom.ext
      change (t.toSource ≫ ((P).map e.inv).hom) ≫ ((P).map e.hom).hom = t.toSource
      rw [Category.assoc, he, Category.comp_id]
    have hc : (Action.res (ModuleCat.{u} R) t.toSourceGroup).map (𝟙 M) ≫ (t').coefficientHom =
        t.coefficientHom := by
      erw [(Action.res (ModuleCat.{u} R) t.toSourceGroup).map_id, Category.id_comp]
      rfl
    change etaleCrossCoverMap Z t.toSourceGroup
      ((t').toSourceHom ≫ (Action.res Z.Etale t.toSourceGroup).map ((P).map e.hom))
      ((Action.res (ModuleCat.{u} R) t.toSourceGroup).map (𝟙 M) ≫ (t').coefficientHom) = _
    erw [hcover, hc]
  have ht : (etaleAssociatedCoverIso R M' e').hom ≫ Ctgt((t')) = Ctgt(t) := by
    change etaleCrossCoverMap Z (Y := Y') (Z := U') (MonoidHom.id H) e'.hom (𝟙 M') ≫
      Ctgt((t')) = _
    rw [etaleCrossCoverMap_comp]
    have hcover : (t').toTargetHom ≫ (Action.res Z.Etale t.toTargetGroup).map e'.hom =
        t.toTargetHom := by
      apply Action.Hom.ext
      change (t.toTarget ≫ e'.inv.hom) ≫ e'.hom.hom = t.toTarget
      have he := congrArg Action.Hom.hom e'.inv_hom_id
      change e'.inv.hom ≫ e'.hom.hom = 𝟙 _ at he
      rw [Category.assoc, he, Category.comp_id]
    change etaleCrossCoverMap Z t.toTargetGroup
      ((t').toTargetHom ≫ (Action.res Z.Etale t.toTargetGroup).map e'.hom)
      ((Action.res (ModuleCat.{u} R) t.toTargetGroup).map (𝟙 M') ≫
        𝟙 ((Action.res (ModuleCat.{u} R) t.toTargetGroup).obj M')) = _
    erw [hcover, (Action.res (ModuleCat.{u} R) t.toTargetGroup).map_id, Category.id_comp]
  apply (cancel_mono Ctgt((t'))).mp
  simp only [Category.assoc]
  rw [(t').sheafMap_targetComparison, ht, t.sheafMap_targetComparison,
    ← inverseImageConstantAssociatedMap_etale_assoc, ← inverseImageConstantAssociatedMap_etale_assoc]
  erw [inverseImageConstantAssociatedMap_crossCover_assoc f R Y (MonoidHom.id G) e.hom (𝟙 M)]
  exact (Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) hs)

end Langlands.Shimura.Coefficients.EtaleTransportDatum
