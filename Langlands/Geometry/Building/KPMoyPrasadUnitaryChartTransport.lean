import Langlands.Geometry.Building.KPMoyPrasadRootModelTransport
import Langlands.GroupScheme.Rational.RootPointLieTorusRestriction

/-! # Transport of valued unitary charts between matched apartments -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {B B' : MaximalUnramified.BuildingData F H} (e : B.S ≅ B'.S) (θ : H ≅ H)
  (he : B.i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)

local notation "K" => inertiaFixedField F

include he in
set_option backward.isDefEq.respectTransparency false in
private theorem subgroupAction_comparison {U : GroupScheme (Spec (CommRingCat.of K))}
    {j : U ⟶ H} {a : characterLattice B.S} {a' : characterLattice B'.S}
    (hj : (RelativeRoot.subgroup B.i a).IsRepresentedBy j)
    (hj' : (RelativeRoot.subgroup B'.i a').IsRepresentedBy (j ≫ θ.hom)) :
    subgroupAction B'.i a' (j ≫ θ.hom) hj' =
      (subgroupAction B.i a j hj).restrict (CommGroupScheme.groupHom e.inv) := by
  have hτ : CommGroupScheme.groupHom e.inv ≫ B.i ≫ θ.hom = B'.i := by
    rw [he, ← Category.assoc]
    change CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫ B'.i = B'.i
    rw [Iso.inv_hom_id]
    exact Category.id_comp _
  have hτX : (CommGroupScheme.groupHom e.inv).hom.hom ≫ B.i.hom.hom ≫ θ.hom.hom.hom =
      B'.i.hom.hom := by
    simpa only [Grp.comp_hom_hom] using congrArg (fun f => f.hom.hom) hτ
  let : Mono ((j ≫ θ.hom).hom.hom) := hj'.1
  apply AutomorphicAction.ext_act
  intro T s g
  apply (cancel_mono (j ≫ θ.hom).hom.hom).mp
  rw [subgroupAction_act_comp, AutomorphicAction.restrict_act]
  conv_rhs =>
    rw [Grp.comp_hom_hom, ← Category.assoc, subgroupAction_act_comp,
      MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  simp only [Grp.comp_hom_hom, Category.assoc, hτX]

private theorem congr_two_nsmul (b : characterLattice B.S) :
    characterLattice.congr e (2 • b) = 2 • characterLattice.congr e b :=
  map_nsmul _ 2 b

variable {a : B.IndivisibleRoot} (Q : ValuedUnitaryHeisenbergCoordinates B a.1)

private def compareCoordinates : ValuedUnitaryRootGroupCoordinates B'
    (B.compareIndivisibleRoot B' e θ he a).1 where
  base := Q.coords.base
  extension := Q.coords.extension
  inclusion := Q.coords.inclusion ≫ θ.hom
  isRootSubgroup := B.isRepresentedBy_comparison B' e θ he Q.coords.isRootSubgroup
  origin := B.apartmentComparison B' e θ he Q.coords.origin
  depth := by
    intro p
    rw [rationalPoints.map_comp_apply]
    exact (RootFunctionFamily.transportEquiv_apply_map e θ Q.coords.origin.val _ _).trans
      (Q.coords.depth p)

private theorem compareRootRep : (RelativeRoot.subgroup B'.i
    (B.compareIndivisibleRoot B' e θ he a).1).IsRepresentedBy (Q.jU ≫ θ.hom) :=
  B.isRepresentedBy_comparison B' e θ he Q.hjU

private theorem compareDoubleRep : (RelativeRoot.subgroup B'.i
    (2 • ((B.compareIndivisibleRoot B' e θ he a).1 : characterLattice B'.S))).IsRepresentedBy
      (Q.j₂ ≫ θ.hom) := by
  change (RelativeRoot.subgroup B'.i (2 • characterLattice.congr e a.1.val)).IsRepresentedBy _
  rw [← map_nsmul]
  exact B.isRepresentedBy_comparison B' e θ he Q.hj₂

private theorem compareRootAct :
    subgroupAction B'.i (B.compareIndivisibleRoot B' e θ he a).1 (Q.jU ≫ θ.hom)
      (Q.compareRootRep e θ he) =
    (subgroupAction B.i a.1 Q.jU Q.hjU).restrict (CommGroupScheme.groupHom e.inv) :=
  subgroupAction_comparison e θ he Q.hjU (Q.compareRootRep e θ he)

private theorem compareDoubleAct :
    subgroupAction B'.i (2 • ((B.compareIndivisibleRoot B' e θ he a).1 : characterLattice B'.S))
      (Q.j₂ ≫ θ.hom) (Q.compareDoubleRep e θ he) =
    (subgroupAction B.i (2 • (a.1 : characterLattice B.S)) Q.j₂ Q.hj₂).restrict
      (CommGroupScheme.groupHom e.inv) :=
  subgroupAction_comparison e θ he Q.hj₂ (Q.compareDoubleRep e θ he)

set_option backward.isDefEq.respectTransparency false in
private def comparePairing (hQ : Q.IsMoyPrasadChart) :
    DoubleRootCommutatorPairing B'.i (B.compareIndivisibleRoot B' e θ he a).1
      (Q.compareRootRep e θ he) (Q.compareDoubleRep e θ he) where
  V := Q.pairing.V
  q := Q.pairing.q
  action := Q.pairing.action.restrict (CommGroupScheme.groupHom e.inv)
  isFppfQuotient := by
    change IsFppfQuotient ((RelativeRoot.subgroup B'.i (2 • characterLattice.congr e a.1.val)).comap
      (Q.jU ≫ θ.hom)) Q.pairing.q
    rw [← congr_two_nsmul, SubgroupFunctor.comap_comp,
      RelativeRoot.subgroup_comap_of_transport e θ he]
    exact Q.pairing.isFppfQuotient
  quasiCompact := Q.pairing.quasiCompact
  weightVectorStructure := hasUniqueWeightVectorStructure_of_coordinates
    B'.isMaximalSplitTorus.1.1
    (mem_relativeRoots.mp (B.compareIndivisibleRoot B' e θ he a).1.2).1
    (hQ.2.2.1.restrict e.inv)
  act_comp := by
    intro T s g
    rw [Q.compareRootAct e θ he, AutomorphicAction.restrict_act, AutomorphicAction.restrict_act]
    exact Q.pairing.act_comp T _ g
  pairing := Q.pairing.pairing
  lift_pairing := by
    intro T g h
    have hl := congrArg (fun z : T ⟶ H.X => z ≫ θ.hom.hom.hom) (Q.pairing.lift_pairing T g h)
    simpa only [Grp.comp_hom_hom, Category.assoc, MonObj.mul_comp, GrpObj.inv_comp] using hl
  lift_mul_pairing := Q.pairing.lift_mul_pairing
  lift_pairing_mul := Q.pairing.lift_pairing_mul
  lift_self_pairing := Q.pairing.lift_self_pairing
  lift_pairing_act := by
    intro T s x y
    rw [Q.compareDoubleAct e θ he]
    simp only [AutomorphicAction.restrict_act]
    exact Q.pairing.lift_pairing_act T _ x y

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- Carry a valued chart to the corresponding root by composing its inclusions
with the ambient isomorphism and reindexing its torus actions. -/
def compare (hQ : Q.IsMoyPrasadChart) : ValuedUnitaryHeisenbergCoordinates B'
    (B.compareIndivisibleRoot B' e θ he a).1 where
  coords := Q.compareCoordinates e θ he
  U := Q.U
  U₂ := Q.U₂
  jU := Q.jU ≫ θ.hom
  hjU := Q.compareRootRep e θ he
  j₂ := Q.j₂ ≫ θ.hom
  hj₂ := Q.compareDoubleRep e θ he
  pairing := Q.comparePairing e θ he hQ
  normalForm := {
    inclusion := Q.normalForm.inclusion
    inclusion_comp := by rw [← Category.assoc, Q.normalForm.inclusion_comp]
    range_inclusion := Q.normalForm.range_inclusion
    sec := Q.normalForm.sec
    sec_comp := Q.normalForm.sec_comp
    one_sec := Q.normalForm.one_sec
    act_sec := by
      intro T s x
      change (subgroupAction B'.i _ _ (Q.compareRootRep e θ he)).act s
        (x ≫ Q.normalForm.sec) =
        (Q.pairing.action.restrict (CommGroupScheme.groupHom e.inv)).act s x ≫ Q.normalForm.sec
      rw [Q.compareRootAct e θ he]
      simp only [AutomorphicAction.restrict_act]
      exact Q.normalForm.act_sec T _ x
    cocycle := Q.normalForm.cocycle
    sec_mul := Q.normalForm.sec_mul }
  d := Q.d
  m := Q.m
  e := Q.e
  e' := Q.e'
  he := Q.he
  he' := Q.he'
  chartData := Q.chartData
  comp_eq := by
    change Q.chartData.ψ ≫ Q.jU ≫ θ.hom = Q.coords.inclusion ≫ θ.hom
    rw [← Q.comp_eq, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- The transported coordinates still see the doubled root. -/
private theorem isDoubleRootCentral_compare (hQ : Q.IsMoyPrasadChart) :
    (Q.compareCoordinates e θ he).IsDoubleRootCentral := by
  intro p
  have h := hQ.1 p
  rw [← rootGroupPoints_transport_iff e θ he, congr_two_nsmul,
    ← rationalPoints.map_comp_apply] at h
  exact h

set_option maxHeartbeats 800000 in
/-- The chart points are unchanged, since the normal form keeps its inclusion and section. -/
private theorem isChart_compare (hQ : Q.IsMoyPrasadChart) : (Q.compare e θ he hQ).IsChart :=
  fun p => hQ.2.1 p

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The doubled-root coordinates remain weight coordinates for the transported root. -/
private theorem doubleWeight_compare (hQ : Q.IsMoyPrasadChart) :
    IsWeightVectorCoordinates (subgroupAction B'.i
      (2 • ((B.compareIndivisibleRoot B' e θ he a).1 : characterLattice B'.S))
      (Q.j₂ ≫ θ.hom) (Q.compareDoubleRep e θ he))
      (2 • ((B.compareIndivisibleRoot B' e θ he a).1 : characterLattice B'.S)) Q.e' := by
  rw [Q.compareDoubleAct e θ he, B.coe_compareIndivisibleRoot B' e θ he a, ← congr_two_nsmul]
  exact hQ.2.2.2.restrict e.inv

/-- The transported chart still satisfies the two weight conditions and the
point identities in the comparison. -/
theorem isMoyPrasadChart_compare (hQ : Q.IsMoyPrasadChart) :
    (Q.compare e θ he hQ).IsMoyPrasadChart :=
  ⟨Q.isDoubleRootCentral_compare e θ he hQ, Q.isChart_compare e θ he hQ,
    hQ.2.2.1.restrict e.inv, Q.doubleWeight_compare e θ he hQ⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The chart's tangent value changes by the differential of the ambient isomorphism. -/
theorem moyPrasadLieValue_compare (hQ : Q.IsMoyPrasadChart)
    (p : SU3Root.rationalParameters Q.coords.base Q.coords.extension) :
    (Q.compare e θ he hQ).moyPrasadLieValue (Q.isMoyPrasadChart_compare e θ he hQ) p =
      GenericLie.map (fixedFieldIntegers F) θ.hom (Q.moyPrasadLieValue hQ p) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm

end Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates
