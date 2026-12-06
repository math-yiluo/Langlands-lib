import Langlands.Shimura.Coefficients.EtaleInverseImageAssociatedSquare

/-! # Base change of an étale coefficient transport datum -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry.EtaleInverseImage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients.EtaleTransportDatum

variable {X Z X' Z' : Scheme.{u}} {p : X' ⟶ X} {q : Z' ⟶ Z} {f : Z ⟶ X} {g : Z' ⟶ X'}
  {G H : Type u} [Group G] [Group H] {R : Type u} [CommRing R]
  {Y : Action X.Etale G} {Y' : Action Z.Etale H}
  {M : Action (ModuleCat.{u} R) G} {M' : Action (ModuleCat.{u} R) H}
  (s : q ≫ f = g ≫ p) (t : EtaleTransportDatum (R := R) f Y Y' M M')

set_option hygiene false in
local notation "B(" f "," U ")" => (etaleTorsorPullbackFunctor f _).obj U
set_option hygiene false in
local notation "e" => etaleTorsorPullbackSquareIso s Y
set_option hygiene false in
local notation "P" => etaleObjectPullback q

/-- Base change of transport keeps the coefficient map and pulls back the
common cover and its maps, using the iterated pullback comparison. -/
def baseChange : EtaleTransportDatum (R := R) g B(p,Y) B(q,Y') M M' where
  group := t.group
  toSourceGroup := t.toSourceGroup
  toTargetGroup := t.toTargetGroup
  cover := B(q,t.cover)
  isFiniteGeometricTorsor := t.isFiniteGeometricTorsor.pullback q
  toSource := (P).map t.toSource ≫ (e).hom.hom
  toSource_comm h := by
    change (P).map (t.cover.ρ h).asHom ≫ (P).map t.toSource ≫ (e).hom.hom =
      ((P).map t.toSource ≫ (e).hom.hom) ≫ (B(g,B(p,Y)).ρ (t.toSourceGroup h)).asHom
    rw [← Functor.map_comp_assoc, t.toSource_comm, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg ((P).map t.toSource ≫ ·) ((e).hom.comm (t.toSourceGroup h))
  toTarget := (P).map t.toTarget
  toTarget_comm h := by
    change (P).map (t.cover.ρ h).asHom ≫ (P).map t.toTarget =
      (P).map t.toTarget ≫ (P).map (Y'.ρ (t.toTargetGroup h)).asHom
    rw [← Functor.map_comp, ← Functor.map_comp, t.toTarget_comm]
  coefficient := t.coefficient
  coefficient_comm := t.coefficient_comm

variable [Etale f] [Etale g]

set_option hygiene false in
local notation "I(" f ")" => inverseImage f R
set_option hygiene false in
local notation "A" => (etaleAssociatedFunctor X Y).obj M
set_option hygiene false in
local notation "A'" => (etaleAssociatedFunctor X' B(p,Y)).obj M
set_option hygiene false in
local notation "κ(" f "," U "," N ")" => (inverseImageConstantAssociatedMap f R U).app N
set_option hygiene false in
local notation "r(" b "," V ")" => (inverseImageIsoRestriction b R).hom.app V
set_option hygiene false in
local notation "t'" => baseChange s t

/-- Base change of the original section transport agrees with the transport
from the pulled-back datum under the two associated coefficient comparisons. -/
@[reassoc]
theorem baseChange_sheafMap (hY' : IsFiniteGeometricTorsor Z Y') :
    squareInverseImageMap R p q f g s A ≫
        (I(q)).map (r(f,A) ≫ t.sheafMap hY') ≫ κ(q,Y',M') =
      (I(g)).map κ(p,Y,M) ≫ r(g,A') ≫ (t').sheafMap (hY'.pullback q) := by
  let d := etaleCrossCoverMap Z' (Y := B(q,Y')) (Z := B(q,t.cover)) t.toTargetGroup
    (((etaleTorsorPullbackFunctor q t.group).map t.toTargetHom))
    (𝟙 ((Action.res (ModuleCat.{u} R) t.toTargetGroup).obj M'))
  have hd : d = etaleCrossCoverMap Z' (t').toTargetGroup (t').toTargetHom
      (𝟙 ((Action.res (ModuleCat.{u} R) (t').toTargetGroup).obj M')) := rfl
  have : IsIso d := hd.symm ▸ (t').isIso_targetComparison (hY'.pullback q)
  have htarget := inverseImageConstantAssociatedMap_crossCover q R Y'
    t.toTargetGroup t.toTargetHom (𝟙 ((Action.res (ModuleCat.{u} R) t.toTargetGroup).obj M'))
  change (I(q)).map (etaleCrossCoverMap Z t.toTargetGroup t.toTargetHom
      (𝟙 ((Action.res (ModuleCat.{u} R) t.toTargetGroup).obj M'))) ≫
        κ(q,t.cover,(Action.res (ModuleCat.{u} R) t.toTargetGroup).obj M') =
    κ(q,Y',M') ≫ d at htarget
  have hsource := inverseImageConstantAssociatedMap_crossCover q R B(f,Y)
    t.toSourceGroup t.toSourceHom t.coefficientHom
  apply (cancel_mono d).mp
  simp only [Category.assoc]
  rw [← htarget, ← Functor.map_comp_assoc, Category.assoc, t.sheafMap_targetComparison,
    ← Category.assoc r(f,A), ← inverseImageConstantAssociatedMap_etale,
    Functor.map_comp, Category.assoc, hsource,
    inverseImageConstantAssociatedMap_square_assoc]
  rw [hd, (t').sheafMap_targetComparison]
  rw [← inverseImageConstantAssociatedMap_etale_assoc]
  congr 3
  change etaleCrossCoverMap Z' (Y := B(g,B(p,Y))) (Z := B(q,B(f,Y))) (MonoidHom.id G)
      (e).hom (𝟙 M) ≫
    etaleCrossCoverMap Z' (Y := B(q,B(f,Y))) (Z := B(q,t.cover)) t.toSourceGroup
      ((etaleTorsorPullbackFunctor q t.group).map t.toSourceHom) t.coefficientHom = _
  rw [etaleCrossCoverMap_comp]
  rfl

end Langlands.Shimura.Coefficients.EtaleTransportDatum
