import Langlands.Shimura.Coefficients.EtaleAssociatedTransportEvaluation

/-! # Étale transport evaluated on a chart of the common cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients.EtaleTransportDatum

variable {X Z : Scheme.{u}} {f : Z ⟶ X} [Etale f] {R : Type u} [CommRing R]
  {G H : Type u} [Group G] [Group H]
  {Y : Action X.Etale G} {Y' : Action Z.Etale H}
  {M : Action (ModuleCat.{u} R) G} {M' : Action (ModuleCat.{u} R) H}
  (t : EtaleTransportDatum (R := R) f Y Y' M M')

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "post" => Langlands.Geometry.EtalePullback.siteMap f
set_option hygiene false in
local notation "ev(" Y "," M "," U "," a ")" => etaleAssociatedSectionEvaluation Y M U a

/-- On a chart of the common cover, the transported section evaluates by
first evaluating on the source chart and then applying the coefficient map. -/
@[reassoc]
theorem sheafMap_sectionEvaluation (hY' : IsFiniteGeometricTorsor Z Y')
    {U : Z.Etale} (a : U ⟶ t.cover.V) :
    (t.sheafMap hY').hom.app (op U) ≫ ev(Y',M',U,a ≫ t.toTarget) =
      ev(Y,M,(post).obj U,(post).map (a ≫ t.toSource) ≫ etalePullbackProjection f Y.V) ≫
        ((Langlands.Geometry.EtalePullback.constantPullbackIso f Mod).hom.app M.V).hom.app (op U) ≫
        ((constantSheaf Z.smallEtaleTopology Mod).map t.coefficient).hom.app (op U) := by
  have h := congrArg (fun r => r.hom.app (op (Over.mk a))) (t.sheafMap_evaluation hY')
  change (t.sheafMap hY').hom.app (op U) ≫ ev(Y',M',U,a ≫ t.toTarget) =
    ((etaleConstantAssociatedPullback f R Y).hom.app M).hom.app (op U) ≫
      ev((etaleTorsorPullbackFunctor f G).obj Y,M,U,a ≫ t.toSource) ≫
        ((constantSheaf Z.smallEtaleTopology Mod).map t.coefficient).hom.app (op U) at h
  rw [h, ← Category.assoc, etaleConstantAssociatedPullback_sectionEvaluation, Category.assoc]

end Langlands.Shimura.Coefficients.EtaleTransportDatum
