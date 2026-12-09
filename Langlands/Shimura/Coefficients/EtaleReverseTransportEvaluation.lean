import Langlands.Shimura.Coefficients.EtaleTransportReverse
import Langlands.Shimura.Coefficients.EtaleInverseImageFrameEvaluation

/-! # Evaluation of reverse transport in an étale frame -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open CategoryTheory Opposite AlgebraicGeometry Langlands.Geometry

universe u

set_option autoImplicit false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable {R : Type u} [CommRing R]
variable {X Z : Scheme.{u}} {f : Z ⟶ X} [Etale f] {G H : Type u} [Group G] [Group H]
  {Y : Action X.Etale G} {Y' : Action Z.Etale H}
  {M : Action (ModuleCat.{u} R) G} {M' : Action (ModuleCat.{u} R) H}

local notation "Mod" => ModuleCat.{u} R
local notation "Const" => constantSheaf (Scheme.smallEtaleTopology Z) Mod
local notation "fY" => (etaleTorsorPullbackFunctor f G).obj Y

/-- Evaluate a restricted associated sheaf in the frame given by a lift into the pulled-back
étale cover. -/
def restrictedAssociatedSectionEvaluation (Y : Action X.Etale G) (M : Action Mod G)
    {U : Z.Etale} (a : U ⟶ (etaleObjectPullback f).obj Y.V) :
    ((EtalePullback.restriction f Mod).obj ((etaleAssociatedFunctor X Y).obj M)).obj.obj (op U) ⟶
      ((Const).obj M.V).obj.obj (op U) :=
  ((etaleConstantAssociatedPullback f R Y).hom.app M).hom.app (op U) ≫
    etaleAssociatedSectionEvaluation ((etaleTorsorPullbackFunctor f G).obj Y) M U a

/-- Evaluation of a restricted section computes the original evaluation in the projected frame,
with the base change comparison on constant coefficients. -/
theorem restrictedAssociatedSectionEvaluation_eq (Y : Action X.Etale G) (M : Action Mod G)
    {U : Z.Etale} (a : U ⟶ (etaleObjectPullback f).obj Y.V) :
    restrictedAssociatedSectionEvaluation Y M a =
      etaleAssociatedSectionEvaluation Y M ((EtalePullback.siteMap f).obj U)
          ((EtalePullback.siteMap f).map a ≫ etalePullbackProjection f Y.V) ≫
        ((EtalePullback.constantPullbackIso f Mod).hom.app M.V).hom.app (op U) :=
  etaleConstantAssociatedPullback_sectionEvaluation Y M a

namespace EtaleTransportDatum

variable (t : EtaleTransportDatum (R := R) f Y Y' M M')
variable (hY : IsFiniteGeometricTorsor X Y)
variable (c' : (Action.res Mod t.toTargetGroup).obj M' ⟶ (Action.res Mod t.toSourceGroup).obj M)

/-- The comparison of the restricted source with the common cover identifies reverse transport
with the cross-cover map from the target associated sheaf with coefficient map `c'`. -/
@[reassoc]
theorem reverseMap_sourceComparison :
    t.reverseMap hY c' ≫ t.sourceComparison = etaleCrossCoverMap Z t.toTargetGroup t.toTargetHom c' := by
  have := t.isIso_sourceComparison hY
  rw [reverseMap, etaleCrossCoverMap_eq_comp t.toTargetGroup t.toTargetHom c']
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- After reverse transport, evaluation in the source lift of a chart of the common cover equals
its evaluation in the target lift followed by the reverse coefficient map. -/
@[reassoc]
theorem reverseMap_sectionEvaluation {U : Z.Etale} (a : U ⟶ t.cover.V) :
    (t.reverseMap hY c').hom.app (op U) ≫
        restrictedAssociatedSectionEvaluation Y M (a ≫ t.toSource) =
      etaleAssociatedSectionEvaluation Y' M' U (a ≫ t.toTarget) ≫
        ((Const).map c'.hom).hom.app (op U) := by
  let r := t.reverseMap hY c'
  let p := (etaleConstantAssociatedPullback f R Y).hom.app M
  let q := etaleCrossCoverMap Z t.toSourceGroup t.toSourceHom
    (𝟙 ((Action.res Mod t.toSourceGroup).obj M))
  let E := etaleAssociatedSectionEvaluation t.cover ((Action.res Mod t.toSourceGroup).obj M) U a
  have h := congrArg (fun k => k.hom.app (op U) ≫ E) (t.reverseMap_sourceComparison hY c')
  change (r.hom.app (op U) ≫ p.hom.app (op U) ≫ q.hom.app (op U)) ≫ E = _ at h
  have hs := etaleCrossCoverMap_sectionEvaluation t.toSourceGroup t.toSourceHom
    (𝟙 ((Action.res Mod t.toSourceGroup).obj M)) a
  change q.hom.app (op U) ≫ E =
    etaleAssociatedSectionEvaluation fY M U (a ≫ t.toSource) ≫
      ((Const).map (𝟙 M.V)).hom.app (op U) at hs
  rw [CategoryTheory.Functor.map_id] at hs
  change q.hom.app (op U) ≫ E =
    etaleAssociatedSectionEvaluation fY M U (a ≫ t.toSource) ≫ 𝟙 _ at hs
  rw [Category.comp_id] at hs
  have ht : (etaleCrossCoverMap Z t.toTargetGroup t.toTargetHom c').hom.app (op U) ≫ E =
      etaleAssociatedSectionEvaluation Y' M' U (a ≫ t.toTarget) ≫
        ((Const).map c'.hom).hom.app (op U) :=
    etaleCrossCoverMap_sectionEvaluation t.toTargetGroup t.toTargetHom c' a
  simpa only [restrictedAssociatedSectionEvaluation, Category.assoc, hs, ht] using h

end EtaleTransportDatum

end Langlands.Shimura.Coefficients
