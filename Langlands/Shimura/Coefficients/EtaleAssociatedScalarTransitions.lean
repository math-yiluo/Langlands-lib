import Langlands.Shimura.Coefficients.ConstantScalarExtension
import Langlands.Shimura.Coefficients.EtaleAssociatedTransport
import Langlands.CategoryTheory.EquivariantDiagramFunctor

/-! # Scalar extension of associated coefficient transitions -/

noncomputable section

universe u uI vI

namespace Langlands.Shimura.Coefficients

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry Langlands.Geometry.EtaleCohomologyAction

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {R S : Type u} [CommRing R] [CommRing S] (s : R →+* S) (X : Scheme.{u})

local notation "J" => X.smallEtaleTopology
local notation "Ext" => sheafExtendScalars s X
local notation "Res" => sheafRestrictScalars s X
set_option hygiene false in
local notation "modExt" => ModuleCat.extendScalars.{u, u, u} s
set_option hygiene false in
local notation "constantR" => constantSheaf J (ModuleCat.{u} R)
set_option hygiene false in
local notation "constantS" => constantSheaf J (ModuleCat.{u} S)
local notation "unit" => sheafExtensionUnit s X

private def constantTensorUnit : constantR ⟶ modExt ⋙ constantS ⋙ Res :=
  Functor.whiskerLeft constantR unit ≫
    Functor.whiskerRight (constantExtendScalarsIso J s).hom Res

section CrossCover

variable {G H : Type u} [Group G] [Group H]
variable {Y : Action X.Etale G} {Z : Action X.Etale H}
variable (φ : H →* G) (a : Z ⟶ (Action.res X.Etale φ).obj Y)
variable {M : Action (ModuleCat.{u} R) G} {N : Action (ModuleCat.{u} R) H}

/-- Tensor extension of a module map across a change of the deck group. -/
abbrev moduleExtensionCrossMap (c : (Action.res (ModuleCat.{u} R) φ).obj M ⟶ N) :
    (Action.res (ModuleCat.{u} S) φ).obj (((modExt).mapAction G).obj M) ⟶
      ((modExt).mapAction H).obj N :=
  ((modExt).mapAction H).map c

/-- Scalar extension commutes with the map induced by a change of covers and an
equivariant coefficient map. -/
theorem constantAssociatedExtendScalarsComparison_crossCover
    (c : (Action.res (ModuleCat.{u} R) φ).obj M ⟶ N) :
    (Ext).map (etaleCrossCoverMap X φ a c) ≫
        (constantAssociatedExtendScalarsComparison s X Z).app N =
      (constantAssociatedExtendScalarsComparison s X Y).app M ≫
        etaleCrossCoverMap X φ a (M := ((modExt).mapAction G).obj M)
          (N := ((modExt).mapAction H).obj N) (moduleExtensionCrossMap s φ c) := by
  let M' := ((modExt).mapAction G).obj M
  let N' := ((modExt).mapAction H).obj N
  let cross := etaleCrossCoverMap X φ a c
  let cross' := etaleCrossCoverMap X φ a (M := M') (N := N') (moduleExtensionCrossMap s φ c)
  let dY := (constantAssociatedExtendScalarsComparison s X Y).app M
  let dZ := (constantAssociatedExtendScalarsComparison s X Z).app N
  let t := constantTensorUnit s X
  let incY := etaleAssociatedInclusion X Y M
  let incZ := etaleAssociatedInclusion X Z N
  let incY' := etaleAssociatedInclusion X Y M'
  let incZ' := etaleAssociatedInclusion X Z N'
  let F := (etaleAssociatedFunctor X Y).obj M
  let FZ := (etaleAssociatedFunctor X Z).obj N
  let productY := productSheaf (R := R) J Y.V
  let productZ := productSheaf (R := R) J Z.V
  let productZ' := productSheaf (R := S) J Z.V
  let b := a.hom
  let f := c.hom
  have hY : (unit).app F ≫ (Res).map (dY ≫ incY') =
      incY ≫ productY.map (t.app M.V) :=
    constantAssociatedExtendScalarsComparison_unit_inclusion s X Y M
  have hZ : (unit).app FZ ≫ (Res).map (dZ ≫ incZ') =
      incZ ≫ productZ.map (t.app N.V) :=
    constantAssociatedExtendScalarsComparison_unit_inclusion s X Z N
  have hCross : cross ≫ incZ =
      incY ≫ coverPullback J b ((constantR).obj M.V) ≫ productZ.map ((constantR).map f) :=
    etaleCrossCoverMap_inclusion φ a b rfl c f rfl
  have hCross' : cross' ≫ incZ' =
      incY' ≫ coverPullback J b ((constantS).obj M'.V) ≫
        productZ'.map ((constantS).map ((modExt).map f)) :=
    etaleCrossCoverMap_inclusion φ a b rfl (moduleExtensionCrossMap s φ c) ((modExt).map f) rfl
  apply (cancel_mono incZ').1
  apply (sheafExtensionHomEquiv s X _ _).injective
  simp only [sheafExtensionHomEquiv_apply, Category.assoc]
  change (unit).app F ≫ (Res).map ((Ext).map cross ≫ dZ ≫ incZ') =
    (unit).app F ≫ (Res).map (dY ≫ cross' ≫ incZ')
  have hUnit : cross ≫ (unit).app FZ = (unit).app F ≫ (Res).map ((Ext).map cross) :=
    (unit).naturality cross
  rw [hCross', (Res).map_comp, ← Category.assoc, ← hUnit, Category.assoc, hZ,
    ← Category.assoc cross, hCross]
  rw [← Category.assoc dY incY', (Res).map_comp, ← Category.assoc ((unit).app F),
    hY, (Res).map_comp]
  change (incY ≫ coverPullback J b ((constantR).obj M.V) ≫
      productZ.map ((constantR).map f)) ≫ productZ.map (t.app N.V) =
    (incY ≫ productY.map (t.app M.V)) ≫
      coverPullback J b ((Res).obj ((constantS).obj M'.V)) ≫
      productZ.map ((Res).map ((constantS).map ((modExt).map f)))
  have hPull : coverPullback J b ((constantR).obj M.V) ≫ productZ.map (t.app M.V) =
      productY.map (t.app M.V) ≫ coverPullback J b ((Res).obj ((constantS).obj M'.V)) :=
    coverPullback_natural J b (t.app M.V)
  have hTensor : (constantR).map f ≫ t.app N.V =
      t.app M.V ≫ (Res).map ((constantS).map ((modExt).map f)) :=
    t.naturality f
  simp only [Category.assoc]
  rw [← reassoc_of% hPull, ← productZ.map_comp, ← productZ.map_comp, hTensor]

end CrossCover

section VaryingCover

variable {I : Type uI} [Category.{vI} I] {D : I ⥤ GrpCat.{u}}
variable (Y : EquivariantDiagram D X.Etale) (hY : ∀ i, IsFiniteGeometricTorsor X (Y.action i))
variable (M : EquivariantDiagram D (ModuleCat.{u} R))

local notation "extended" => (EquivariantDiagram.mapFunctor (modExt)).obj M

/-- Scalar extension of associated sheaves on a diagram of finite geometric torsors
is compatible with every transition. -/
def constantAssociatedExtendScalarsVaryingComparison :
    etaleAssociatedVaryingSystem X Y hY M ⋙ (Ext) ⟶
      etaleAssociatedVaryingSystem X Y hY (extended) where
  app i := (constantAssociatedExtendScalarsComparison s X (Y.action i)).app (M.action i)
  naturality {i j} f := by
    let d k := (constantAssociatedExtendScalarsComparison s X (Y.action k)).app (M.action k)
    let Mres := (Action.res (ModuleCat.{u} R) (D.map f).hom).obj (M.action j)
    let dres := (constantAssociatedExtendScalarsComparison s X (Y.action i)).app Mres
    let cmpR := (etaleAssociatedComparison X Y f).app M
    let cmpS := (etaleAssociatedComparison X Y f).app (extended)
    let redR := (etaleAssociatedReduction X Y f).app M
    let redS := (etaleAssociatedReduction X Y f).app (extended)
    let trR := (etaleAssociatedVaryingSystem X Y hY M).map f
    let trS := (etaleAssociatedVaryingSystem X Y hY (extended)).map f
    have hRed : (Ext).map redR ≫ dres = d i ≫ redS :=
      (constantAssociatedExtendScalarsComparison s X (Y.action i)).naturality (M.transition f)
    have hCmp : (Ext).map cmpR ≫ dres = d j ≫ cmpS := by
      have h := constantAssociatedExtendScalarsComparison_crossCover s X (D.map f).hom
        (Y.transition f) (𝟙 Mres)
      rw [show moduleExtensionCrossMap s (D.map f).hom (𝟙 Mres) =
        𝟙 (((modExt).mapAction (D.obj i)).obj Mres) from ((modExt).mapAction (D.obj i)).map_id _]
        at h
      exact h
    have hR : trR ≫ cmpR = redR := etaleAssociatedTransition_comparison X Y hY f M
    have hS : trS ≫ cmpS = redS := etaleAssociatedTransition_comparison X Y hY f (extended)
    let : IsIso cmpS := etaleAssociatedComparison_app_isIso X Y hY f (extended)
    change (Ext).map trR ≫ d j = d i ≫ trS
    apply (cancel_mono cmpS).1
    rw [Category.assoc, ← hCmp, ← Category.assoc, ← (Ext).map_comp, hR, hRed,
      Category.assoc, hS]

end VaryingCover

end Langlands.Shimura.Coefficients
