import Langlands.Endoscopy.Rigid.Global.RestrictedCoordinates
import Langlands.Endoscopy.Rigid.Global.RefinedFamily
import Langlands.Endoscopy.Rigid.Global.ScCenterCharacter
import Langlands.Endoscopy.Rigid.Global.CorrectedPoint

/-! # The refinement on a matching torus and its central correction -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois Multiplicative
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data DualTorusLift
open Stabilization.Elliptic Stabilization.StandardModel PlusDescent
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {v : Place F}

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure (Completion v)

theorem torus_square_atCompletion {X Y : TorusObject F} {u : X.S ⟶ Y.S} {b : X.Sbar ⟶ Y.Sbar}
    (h : X.q ≫ b = u ≫ Y.q) (v : Place F) :
    (completedPair X v).q ≫ completionMap v b = completionMap v u ≫ (completedPair Y v).q := by
  change completionMap v X.q ≫ completionMap v b = completionMap v u ≫ completionMap v Y.q
  unfold completionMap
  rw [← _root_.CategoryTheory.Functor.map_comp, ← _root_.CategoryTheory.Functor.map_comp, h]

section Pull

variable {X Y : TorusObject F} (u : X.S ⟶ Y.S) (b : X.Sbar ⟶ Y.Sbar)
  (h : X.q ≫ b = u ≫ Y.q)

/-- Pullback on plus points for a global square, after completion. -/
def torusPlacePull : TorusDualPlus («K» := M) (completedPair Y v) →*
    TorusDualPlus («K» := M) (completedPair X v) :=
  torusPlusPull (X := completedPair X v) (Y := completedPair Y v) (L := M)
    (completionMap v u) (completionMap v b) (torus_square_atCompletion (X := X) (Y := Y) h v)

theorem torusPlacePull_coordinates (ιF : PlaceEmbeddings F K) (hX : IsTorusPair X) (hY : IsTorusPair Y)
    (t : TorusDualPlus («K» := M) (completedPair Y v)) (x : Ylat F K X.Sbar) :
    torusPlaceCoordinates ιF hX v (torusPlacePull (X := X) (Y := Y) (v := v) u b h t) (ofAdd x) =
      torusPlaceCoordinates ιF hY v t (ofAdd (latticeMap b x)) := by
  rw [torusPlaceCoordinates_apply, torusPlacePull, torusPlusPull_apply,
    torusPlaceCoordinates_apply, completionLattice_map ιF v b hX.global.isTorus_bar hY.global.isTorus_bar]
  rfl

end Pull

namespace RefinedFamily

variable {S : Langlands.Endoscopy.Global.Setting F} {D : S.Datum}
  {R : Langlands.Endoscopy.Global.Realization D}
  {B : CoverDiagram S.twist.star.G} {a : CompatibleChoices B.p}
  {l : CommonLift D S.dualModel a} {b : Choice F R.group.G} (P : RefinedFamily R l b)
  {c : CentralAdjustment (D.localizeStandard v)} (r : l.LocalFactors c)

local notation "V" => P.center.choices.torusPair P.center.valid
local notation "hV" => P.center.choices.torusPair_valid P.center.valid

theorem restricted_coordinates :
    torusPlaceCoordinates (settingEmbeddings S) hV v
      (restrictAtPlace P.center.valid P.center.choices v (P.refinement r)) = P.barPoint r := by
  rw [restrictAtPlace_coordinates, P.refinement_coordinates]

variable (s : Choice F S.twist.star.G)
local notation "U" => B.groupTorusPair s
local notation "hU" => B.groupTorusPair_valid s

/-- Transport the restricted refinement along a square of torus quotients. -/
def onTorus (u : (U).S ⟶ (V).S) (ubar : (U).Sbar ⟶ (V).Sbar)
    (h : (U).q ≫ ubar = u ≫ (V).q) : TorusDualPlus («K» := M) (completedPair U v) :=
  torusPlacePull (X := U) (Y := V) (v := v) u ubar h
    (restrictAtPlace P.center.valid P.center.choices v (P.refinement r))

theorem onTorus_coordinates (u : (U).S ⟶ (V).S) (ubar : (U).Sbar ⟶ (V).Sbar)
    (h : (U).q ≫ ubar = u ≫ (V).q) (x : Ylat F K (U).Sbar) :
    torusPlaceCoordinates (settingEmbeddings S) hU v (P.onTorus r s u ubar h) (ofAdd x) =
      P.barPoint r (ofAdd (latticeMap («K» := K) ubar x)) := by
  exact (torusPlacePull_coordinates (X := U) (Y := V) (v := v) u ubar h (settingEmbeddings S) hU hV
    (restrictAtPlace P.center.valid P.center.choices v (P.refinement r)) x).trans
      (DFunLike.congr_fun (P.restricted_coordinates r) _)

end RefinedFamily

namespace CoverDiagram

variable {G : GroupScheme (Spec (CommRingCat.of F))} (B : CoverDiagram G)
  (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (s : Choice F G) (a : CompatibleChoices B.p)
  {y : Multiplicative (a.source.lattice (AlgebraicClosure F)) →* ℂˣ}
  (c : Factors (a.source.corootImage (AlgebraicClosure F)) a.adjointLattice y) (v : Place F)

local notation "hc" => B.scPair_valid K
local notation "t" => B.scTori s

theorem scRestriction_factor_coordinates (x : (t).target.lattice K) (z : a.target.lattice K)
    (hx : project K (hc).reductive_bar (t).target x = project K (hc).reductive_bar a.target z) :
    torusPlaceCoordinates ιF (B.scTorusPair_valid s) v
      (B.scRestriction s v (B.scFactorAt ιF t a c v)) (ofAdd x) = c.sc (ofAdd z) := by
  change torusPlaceCoordinates ιF ((t).torusPair_valid (hc)) v
    (restrictAtPlace (hc) t v (B.scFactorAt ιF t a c v)) (ofAdd x) = _
  rw [restrictAtPlace_coordinates]
  change B.scFactorAt ιF t a c v (ofAdd (Submodule.Quotient.mk
    (fundamentalCompletion ιF v (t).target (hc).reductive_bar
      (project K (hc).reductive_bar (t).target x)))) = _
  rw [hx, project_eq_symm]
  exact B.scFactorAt_apply ιF t a c v z

end CoverDiagram

end Langlands.Endoscopy.Rigid.Global
