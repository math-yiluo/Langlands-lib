import Langlands.Endoscopy.Rigid.Global.RelativeProduct

/-! # Local classes on the simply connected preimage torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois Multiplicative
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data CoverDiagram
open Stabilization.Elliptic Stabilization.StandardModel
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {W : LocalExtensions F} {v : Place F}

namespace CoverDiagram

variable {G H : GroupScheme (Spec (CommRingCat.of F))} {B : CoverDiagram G}
  {ιF : PlaceEmbeddings F (AlgebraicClosure F)} {E : PExtension ιF}
  {ψ : LocalGroupIso G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {C : B.Family hH hψ E W} {s : Choice F G}

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure (Completion v)
local notation "T" => B.scTorusPair s
local notation "U" => B.groupTorusPair s
local notation "hT" => B.scTorusPair_valid s
local notation "hU" => B.groupTorusPair_valid s
local notation "i" => Choice.scInclusion (B.withCover s)
local notation "j" => Choice.inclusion (CompatibleChoices.target (B.scTori s))
local notation "f" => Choice.scToTorus (B.withCover s)

/-- A local class over the fixed simply connected rigidifying class.
No global torus class is required. -/
structure TorusLiftAt (C : B.Family hH hψ E W) (s : Choice F G) (v : Place F) where
  x : Rigid.SchemeRigidH1 (W v) (atCompletion v (B.scTorusPair s).z)
  mapsTo : Rigid.schemeMap (W v) (atCompletion v (B.scTorusPair s).z) (atCompletion v B.scCenter)
    (atCompletion v (B.withCover s).scInclusion) (atCompletion v (𝟙 (B.scTorusPair s).Z))
    (square_atCompletion ((B.scTorus_comp s).trans (Category.id_comp B.scCenter).symm) v) x =
      schemeLocalization B.scCenter (C.maps v) (RigidH1.mk E C.lift.val)

/-- Localization supplies such a class at the rational reference. -/
def ReferenceLift.torusLiftAt {δ : RationalPoint K G} {δ' : RationalPoint K H}
    (d : ReferenceLift C s δ δ') (v : Place F) : TorusLiftAt C s v where
  x := schemeLocalization (T).z (C.maps v) (RigidH1.mk E d.cocycle)
  mapsTo := d.lift.map_localization (C.maps v) (B.scTorus_comp s)

variable (u : TorusLiftAt C s v)

/-- Push the local class down to the original torus. -/
def TorusLiftAt.project : Rigid.SchemeRigidH1 (W v) (atCompletion v (U).z) :=
  Rigid.schemeMap (W v) (atCompletion v (T).z) (atCompletion v (U).z)
    (CommGroupScheme.groupHom (completionMap v f)) (atCompletion v B.centerMap)
    (square_atCompletion (B.torus_square s) v) u.x

/-- The uncorrected pairing on the original torus. -/
def TorusLiftAt.original (t : TorusDualPlus («K» := M) (completedPair U v)) : PairingInput W v :=
  ⟨completedPair U v, (hU).local v, u.project, t⟩

/-- The pairing with the central correction removed from the dual point. -/
def TorusLiftAt.adjusted (y : B.ScPlusAt v)
    (t : TorusDualPlus («K» := M) (completedPair U v)) : PairingInput W v :=
  ⟨completedPair T v, (hT).local v, u.x, B.correctedPoint s v y t⟩

theorem TorusLiftAt.adjusted_term (hW : W.IsCanonical) (y : B.ScPlusAt v)
    (t : TorusDualPlus («K» := M) (completedPair U v)) (α : ℂ) :
    (u.adjusted y t).term hW α =
      (B.correction hW C.maps C.lift.val v y : ℂ) * (u.original t).term hW α := by
  have he : B.correction hW C.maps C.lift.val v y * ((u.original t).value hW)⁻¹ =
      ((u.adjusted y t).value hW)⁻¹ := by
    unfold correction
    rw [← u.mapsTo]
    apply corrected_pairing ((hT).local v) (completedReductivePair_valid B.scPair v (B.scPair_valid K))
      («i» := atCompletion v i) («j» := atCompletion v j) (B.scTorus_local_square s v)
      (localReductiveFamily_spec hW v) (atCompletion v (𝟙 (T).Z))
      (square_atCompletion ((B.scTorus_comp s).trans (Category.id_comp B.scCenter).symm) v)
      (localTorusFamily_spec hW v) ((hU).local v) (completionMap v f)
      (completionMap v (B.quotientTorusMap s)) (atCompletion v B.centerMap)
      (square_atCompletion (B.torus_square s) v) (B.local_quotientTorusMap_comp s v)
      u.x (B.correctedPoint s v y t) y t
    intro w
    change (B.correctedPoint s v y t * B.scRestriction s v y) _ = _
    rw [correctedPoint, MonoidHom.mul_apply, MonoidHom.div_apply, div_eq_mul_inv, inv_mul_cancel_right]
    rfl
  rw [PairingInput.term, PairingInput.term, ← he, Units.val_mul, mul_left_comm]

end CoverDiagram

namespace RefinedFamily

variable {S : Langlands.Endoscopy.Global.Setting F} {D : S.Datum}
  {R : Langlands.Endoscopy.Global.Realization D} {B : CoverDiagram S.twist.star.G}
  {a : CompatibleChoices B.p} {l : CommonLift D S.dualModel a} {b : Choice F R.group.G}
  (P : RefinedFamily R l b) {s : Choice F S.twist.star.G} (w : TorusMatch P.center s)
  {H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso S.twist.star.G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension (settingEmbeddings S)} {C : B.Family hH hψ E W}
  {c : CentralAdjustment (D.localizeStandard v)} (r : l.LocalFactors c) (u : TorusLiftAt C s v)

local notation "ι" => settingEmbeddings S

/-- The corrected pairing input for a matched torus and a local lift. -/
def liftedInput : PairingInput W v :=
  u.adjusted (B.scFactorAt ι (B.scTori s) a r.parts v) (P.matchedPoint w r)

/-- Both local adjustments disappear already at the level of the pairing input. -/
theorem liftedInput_congr {c' : CentralAdjustment (D.localizeStandard v)} (r' : l.LocalFactors c') :
    P.liftedInput w r u = P.liftedInput w r' u := by
  have he := torusPlaceCoordinates_injective ι (B.scTorusPair_valid s) v
    ((P.correctedPoint_eq w r).trans (P.correctedPoint_eq w r').symm)
  unfold liftedInput TorusLiftAt.adjusted
  rw [he]

theorem liftedInput_term (hW : W.IsCanonical) (α : ℂ) :
    (P.liftedInput w r u).term hW α = (correctionAt (s := s) C hW r : ℂ) *
      (u.original (P.matchedPoint w r)).term hW α :=
  u.adjusted_term hW _ _ α

theorem liftedInput_reference {δ : RationalPoint (AlgebraicClosure F) S.twist.star.G}
    {δ' : RationalPoint (AlgebraicClosure F) H} (d : ReferenceLift C s δ δ')
    (hW : W.IsCanonical) (α : ℂ) :
    (P.liftedInput w r (d.torusLiftAt v)).term hW α = P.correctedReferenceValue w r d hW α :=
  P.liftedInput_term w r (d.torusLiftAt v) hW α

end RefinedFamily
end Langlands.Endoscopy.Rigid.Global
