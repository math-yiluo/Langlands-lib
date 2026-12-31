import Langlands.Endoscopy.Rigid.Global.RationalReference

/-! # Trivial rigidification and the quasi-split reference normalization -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data CoverDiagram
open GroupScheme.GaloisPointComparison TransferFactor
open Stabilization.Elliptic Stabilization.StandardModel
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

namespace CoverDiagram

universe u

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {G : GroupScheme (Spec (CommRingCat.of F))} (B : CoverDiagram G) (s : Choice F G)
  {E : PExtension ιF} {W : LocalExtensions F} (L : ∀ v, LocalizingMap v E (W v))

local notation "K" => AlgebraicClosure F
local notation "T" => B.scTorusPair s
local notation "U" => B.groupTorusPair s

/-- The same point on both sides of the identity twist needs no conjugation. -/
def trivialReference (δ : RationalPoint K G) : ReferenceLift (B.trivialFamily L) s δ δ where
  conj := 1
  conj_eq := by
    rw [map_one, one_mul, inv_one, mul_one]
    rfl
  cocycle := 1
  lift := by
    intro e
    change affinePointsTarget (T).S.toGrp (B.withCover s).scInclusion (CommAlgCat.of F K) 1 =
      (1 : B.sc.affinePoints (CommAlgCat.of F K))⁻¹ * 1 * E.proj e • 1
    rw [map_one, inv_one, one_mul, smul_one, one_mul]

variable (v : Place F)

local notation "M" => AlgebraicClosure (Completion v)
local notation "Av" => CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v))

theorem projectedClass_unit : B.projectedClass s L v (RigidH1.mk E 1) = 1 := by
  apply congrArg (Rigid.RigidH1.mk (W v))
  apply Subtype.ext
  apply Subtype.ext
  funext e
  change (baseChanged F (Completion v) (T).S.toGrp).affinePointsTarget
    (atCompletion v (CommGroupScheme.groupHom (B.withCover s).scToTorus)) Av
    (localizePoint ιF v (T).S.toGrp 1) = 1
  rw [map_one, map_one]

theorem projectedPairing_unit (hW : W.IsCanonical)
    (t : TorusDualPlus («K» := M) (completedPair U v)) :
    torusPlacePairing hW (B.groupTorusPair_valid s) v (B.projectedClass s L v (RigidH1.mk E 1)) t =
      1 := by
  rw [projectedClass_unit]
  have h := torusPlacePairing_equiv ιF hW (B.groupTorusPair_valid s) v 0 t
  rw [AddEquiv.map_zero, Submodule.coe_zero, LinearEquiv.map_zero,
    ofAdd_zero, map_one] at h
  exact h

end CoverDiagram

namespace RefinedFamily

variable {F : Type} [Field F] [NumberField F] {S : Langlands.Endoscopy.Global.Setting F}
  {D : S.Datum} {R : Langlands.Endoscopy.Global.Realization D}
  {B : CoverDiagram S.twist.star.G} {a : CompatibleChoices B.p}
  {l : CommonLift D S.dualModel a} {b : Choice F R.group.G} (P : RefinedFamily R l b)
  {s : Choice F S.twist.star.G} (w : TorusMatch P.center s)
  {E : PExtension (settingEmbeddings S)} {W : LocalExtensions F} (hW : W.IsCanonical)
  (L : ∀ v, LocalizingMap v E (W v)) {v : Place F}
  {c : CentralAdjustment (D.localizeStandard v)} (r : l.LocalFactors c)

local notation "K" => AlgebraicClosure F

theorem correctionAt_trivial : correctionAt (s := s) (B.trivialFamily L) hW r = 1 :=
  B.correction_unitLift hW L v _

theorem referenceValue_trivial (δ : RationalPoint K S.twist.star.G) (z : ℂ) :
    P.referenceValue w r (B.trivialReference s L δ) hW z = z := by
  unfold referenceValue
  rw [show (B.trivialReference s L δ).cocycle = 1 from rfl, show (B.trivialFamily L).maps = L from rfl,
    B.projectedPairing_unit s L v hW, inv_one, Units.val_one, mul_one]

/-- On the trivial family the quasi-split evaluation itself is a rigid
factor value, and the correction is one, for every local adjustment. -/
theorem trivial_reference (t : rationalPoints b.torus.toGrp) (A : P.FactorInput w v)
    (hs : Rigid.pointCentralizer (sectionPoint K (w.originalSection t)).val ≤
      pointSubgroup K s.inclusion) :
    A.IsValue t (B.trivialFamily L) hW (w.originalSection t) r (A.eval t) ∧
      correctionAt (s := s) (B.trivialFamily L) hW r = 1 := by
  have h := A.isValue_reference t hW r hs
    (B.trivialReference s L (sectionPoint K (w.originalSection t)))
  rw [referenceValue_trivial] at h
  exact ⟨h, correctionAt_trivial (s := s) hW L r⟩

end RefinedFamily
end Langlands.Endoscopy.Rigid.Global
