import Langlands.Shimura.Coefficients.EtaleAssociatedTransportChart
import Langlands.Shimura.Coefficients.SitePostProductSections

/-! # Transport of product sections on the étale common cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Geometry.EtalePullback

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

variable {X Z : Scheme.{u}} {f : Z ⟶ X} [Etale f] {R : Type u} [CommRing R]

/-- The product map obtained by postcomposing a lift into a pulled-back étale cover. -/
theorem sitePostProductHom_etale {V : X.Etale} {B : Z.Etale}
    (a : B ⟶ (etaleObjectPullback f).obj V) (W : Z.Etale) :
    sitePostProductHom (siteMap f) ((siteMap f).map a ≫ etalePullbackProjection f V) W =
      (siteMap f).map (prod.map a (𝟙 W)) ≫ etaleProductPullbackHom f V W := by
  apply prod.hom_ext
  · simp only [sitePostProductHom, prod.lift_fst, etaleProductPullbackHom, Category.assoc,
      ← Functor.map_comp_assoc, prod.map_fst]
  · simp only [sitePostProductHom, prod.lift_snd, etaleProductPullbackHom, Category.assoc,
      ← Functor.map_comp, prod.map_snd, Category.comp_id]

namespace EtaleTransportDatum

variable {G H : Type u} [Group G] [Group H]
  {Y : Action X.Etale G} {Y' : Action Z.Etale H}
  {M : Action (ModuleCat.{u} R) G} {M' : Action (ModuleCat.{u} R) H}
  (t : EtaleTransportDatum (R := R) f Y Y' M M')

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "E" => siteMap f
set_option hygiene false in
local notation "η" => ((constantPullbackIso f Mod).hom.app M.V)
set_option hygiene false in
local notation "C(" X "," V ")" => (constantSheaf (Scheme.smallEtaleTopology X) Mod).obj V

/-- The map from the postcomposed common cover to the original source cover. -/
def toSourcePost : (E).obj t.cover.V ⟶ Y.V :=
  (E).map t.toSource ≫ etalePullbackProjection f Y.V

/-- Restricted to product sections over the common cover, étale transport
restricts the original product section along the source map and applies
the constant coefficient comparison and coefficient morphism. -/
@[reassoc]
theorem sheafMap_commonProduct (hY' : IsFiniteGeometricTorsor Z Y') (V : Z.Etale) :
    (t.sheafMap hY').hom.app (op V) ≫ (etaleAssociatedInclusion Z Y' M').hom.app (op V) ≫
      C(Z,M'.V).obj.map (prod.map t.toTarget (𝟙 V)).op =
    (etaleAssociatedInclusion X Y M).hom.app (op ((E).obj V)) ≫
      C(X,M.V).obj.map (sitePostProductHom E t.toSourcePost V).op ≫
      (η).hom.app (op (t.cover.V ⨯ V)) ≫
      ((constantSheaf Z.smallEtaleTopology Mod).map t.coefficient).hom.app (op (t.cover.V ⨯ V)) := by
  have h := congrArg (fun r => r.hom.app (op V)) (t.sheafMap_inclusion hY')
  let W := (etaleObjectPullback f).obj Y.V
  change (t.sheafMap hY').hom.app (op V) ≫ (etaleAssociatedInclusion Z Y' M').hom.app (op V) ≫
      C(Z,M'.V).obj.map (prod.map t.toTarget (𝟙 V)).op =
    ((etaleConstantAssociatedPullback f R Y).hom.app M).hom.app (op V) ≫
      (etaleAssociatedInclusion Z ((etaleTorsorPullbackFunctor f G).obj Y) M).hom.app (op V) ≫
      C(Z,M.V).obj.map (prod.map t.toSource (𝟙 V)).op ≫
      ((constantSheaf Z.smallEtaleTopology Mod).map t.coefficient).hom.app (op (t.cover.V ⨯ V)) at h
  have hι := congrArg (fun r => r.hom.app (op V)) (etaleConstantAssociatedPullback_hom_inclusion f R Y M)
  change ((etaleConstantAssociatedPullback f R Y).hom.app M).hom.app (op V) ≫
      (etaleAssociatedInclusion Z ((etaleTorsorPullbackFunctor f G).obj Y) M).hom.app (op V) =
    (etaleAssociatedInclusion X Y M).hom.app (op ((E).obj V)) ≫
      C(X,M.V).obj.map (etaleProductPullbackHom f Y.V V).op ≫ (η).hom.app (op (W ⨯ V)) at hι
  rw [h, ← Category.assoc (((etaleConstantAssociatedPullback f R Y).hom.app M).hom.app (op V))]
  rw [hι]
  simp only [Category.assoc]
  have he := (η).hom.naturality (prod.map t.toSource (𝟙 V)).op
  change C(X,M.V).obj.map ((E).map (prod.map t.toSource (𝟙 V))).op ≫
    (η).hom.app (op (t.cover.V ⨯ V)) = (η).hom.app (op (W ⨯ V)) ≫
      C(Z,M.V).obj.map (prod.map t.toSource (𝟙 V)).op at he
  rw [← reassoc_of% he, ← Functor.map_comp_assoc, ← op_comp,
    ← sitePostProductHom_etale t.toSource V]
  rfl

/-- The common-cover section identity as a morphism to the product section sheaf. -/
@[reassoc]
theorem sheafMap_commonProductMap (hY' : IsFiniteGeometricTorsor Z Y') :
    t.sheafMap hY' ≫ etaleAssociatedInclusion Z Y' M' ≫
      coverPullback Z.smallEtaleTopology t.toTarget C(Z,M'.V) =
    (restriction f Mod).map (etaleAssociatedInclusion X Y M) ≫
      sitePostProductSheafMap E R t.toSourcePost C(X,M.V) ≫
      (productSheaf Z.smallEtaleTopology t.cover.V).map (η) ≫
      (productSheaf Z.smallEtaleTopology t.cover.V).map
        ((constantSheaf Z.smallEtaleTopology Mod).map t.coefficient) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  exact t.sheafMap_commonProduct hY' V.unop

end EtaleTransportDatum

end Langlands.Shimura.Coefficients
