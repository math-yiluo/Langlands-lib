import Langlands.Shimura.Coefficients.EtaleAssociatedTransport
import Langlands.Shimura.Coefficients.CrossCoverEvaluation

/-! # Evaluation of an étale transporter on its common cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

namespace Langlands.Shimura.Coefficients

open Langlands.Geometry

variable {X Z : Scheme.{u}} {f : Z ⟶ X} [Etale f] {R : Type u} [CommRing R]
  {G H : Type u} [Group G] [Group H]
  {Y : Action X.Etale G} {Y' : Action Z.Etale H}
  {M : Action (ModuleCat.{u} R) G} {M' : Action (ModuleCat.{u} R) H}

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "J" => Scheme.smallEtaleTopology Z
set_option hygiene false in
local notation "F(" V ")" => (constantSheaf J Mod).obj V

namespace EtaleTransportDatum

variable (t : EtaleTransportDatum (R := R) f Y Y' M M')

set_option hygiene false in
local notation "restrictCover" => (J).overPullback Mod t.cover.V
set_option hygiene false in
local notation "fY" => (etaleTorsorPullbackFunctor f G).obj Y

/-- On the common cover the actual transport map sends the evaluation in
the source frame to the evaluation in the target frame by the coefficient map. -/
@[reassoc]
theorem sheafMap_evaluation (hY' : IsFiniteGeometricTorsor Z Y') :
    (restrictCover).map (t.sheafMap hY') ≫
        associatedEvaluationAlong J Y' t.toTarget
          (((constantSheaf J Mod).mapAction H).obj M') =
      (restrictCover).map ((etaleConstantAssociatedPullback f R Y).hom.app M) ≫
        associatedEvaluationAlong J fY t.toSource
          (((constantSheaf J Mod).mapAction G).obj M) ≫
        (restrictCover).map ((constantSheaf J Mod).map t.coefficient) := by
  have h := congrArg (fun r => (restrictCover).map r ≫ productEvaluation J t.cover F(M'.V))
    (t.sheafMap_inclusion hY')
  simp only [Functor.map_comp, Category.assoc, productEvaluation_natural,
    coverPullback_productEvaluation, coverPullback_productEvaluation_assoc, etaleAssociatedInclusion] at h
  simp only [associatedEvaluationAlong, Category.assoc]
  exact h

end EtaleTransportDatum

/-- A lift to a pulled-back étale cover evaluates on the same graph as its
projection into the original cover. -/
theorem etaleProductPullbackHom_graph {V : X.Etale} {U : Z.Etale}
    (a : U ⟶ (etaleObjectPullback f).obj V) :
    (EtalePullback.siteMap f).map (prod.lift a (𝟙 U)) ≫ etaleProductPullbackHom f V U =
      prod.lift ((EtalePullback.siteMap f).map a ≫ etalePullbackProjection f V) (𝟙 _) := by
  apply prod.hom_ext
  · simp only [etaleProductPullbackHom, Category.assoc, prod.lift_fst]
    rw [← (EtalePullback.siteMap f).map_comp_assoc, prod.lift_fst]
  · simp only [etaleProductPullbackHom, Category.assoc, prod.lift_snd]
    rw [← (EtalePullback.siteMap f).map_comp, prod.lift_snd, (EtalePullback.siteMap f).map_id]

set_option hygiene false in
local notation "post" => EtalePullback.siteMap f
set_option hygiene false in
local notation "JX" => Scheme.smallEtaleTopology X

/-- Evaluate an associated section along a chosen lift of the chart into the cover. -/
def etaleAssociatedSectionEvaluation {T : Scheme.{u}} {G : Type u} [Group G]
    (Y : Action T.Etale G) (M : Action Mod G) (U : T.Etale) (a : U ⟶ Y.V) :
    ((etaleAssociatedFunctor T Y).obj M).obj.obj (op U) ⟶
      ((constantSheaf T.smallEtaleTopology Mod).obj M.V).obj.obj (op U) :=
  (etaleAssociatedInclusion T Y M).hom.app (op U) ≫
    ((constantSheaf T.smallEtaleTopology Mod).obj M.V).obj.map (prod.lift a (𝟙 U)).op

/-- Evaluation of a restricted associated section is the original evaluation
at the lift projected to the original cover, followed by the constant comparison. -/
theorem etaleConstantAssociatedPullback_sectionEvaluation (Y : Action X.Etale G) (M : Action Mod G)
    {U : Z.Etale} (a : U ⟶ (etaleObjectPullback f).obj Y.V) :
    ((etaleConstantAssociatedPullback f R Y).hom.app M).hom.app (op U) ≫
        etaleAssociatedSectionEvaluation ((etaleTorsorPullbackFunctor f G).obj Y) M U a =
      etaleAssociatedSectionEvaluation Y M ((post).obj U)
          ((post).map a ≫ etalePullbackProjection f Y.V) ≫
        ((EtalePullback.constantPullbackIso f Mod).hom.app M.V).hom.app (op U) := by
  let e := (EtalePullback.constantPullbackIso f Mod).hom.app M.V
  let T := (constantSheaf JX Mod).obj M.V
  let T' := F(M.V)
  let v := prod.lift a (𝟙 U)
  have hIncl := congrArg (fun r => r.hom.app (op U)) (etaleConstantAssociatedPullback_hom_inclusion f R Y M)
  unfold etaleAssociatedSectionEvaluation
  rw [← Category.assoc]
  change (((etaleConstantAssociatedPullback f R Y).hom.app M).hom.app (op U) ≫
      (etaleAssociatedInclusion Z ((etaleTorsorPullbackFunctor f G).obj Y) M).hom.app (op U)) ≫
          T'.obj.map v.op =
    ((etaleAssociatedInclusion X Y M).hom.app (op ((post).obj U)) ≫
      T.obj.map (prod.lift ((post).map a ≫ etalePullbackProjection f Y.V)
        (𝟙 ((post).obj U))).op) ≫ e.hom.app (op U)
  change ((etaleConstantAssociatedPullback f R Y).hom.app M).hom.app (op U) ≫
      (etaleAssociatedInclusion Z ((etaleTorsorPullbackFunctor f G).obj Y) M).hom.app (op U) =
    (etaleAssociatedInclusion X Y M).hom.app (op ((post).obj U)) ≫
      T.obj.map (etaleProductPullbackHom f Y.V U).op ≫
        e.hom.app (op (((etaleObjectPullback f).obj Y.V) ⨯ U)) at hIncl
  rw [hIncl]
  simp only [Category.assoc]
  erw [← e.hom.naturality v.op]
  change _ ≫ T.obj.map (etaleProductPullbackHom f Y.V U).op ≫
      T.obj.map ((post).map v).op ≫ e.hom.app (op U) = _
  rw [← T.obj.map_comp_assoc, ← op_comp, etaleProductPullbackHom_graph]

end Langlands.Shimura.Coefficients
