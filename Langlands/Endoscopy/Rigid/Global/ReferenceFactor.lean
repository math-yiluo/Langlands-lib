import Langlands.Endoscopy.Rigid.Global.LocalReference
import Langlands.Endoscopy.Rigid.LevelProjSepClosedProof

/-! # The local rigid factor at a matched rational reference pair -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.RefinedFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative Galois
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data CoverDiagram
open Stabilization.Elliptic Stabilization.StandardModel
open scoped _root_.CategoryTheory.MonObj
open TwistedConjugacy GroupScheme.GaloisPointComparison TransferFactor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {S : Langlands.Endoscopy.Global.Setting F}
  {D : S.Datum} {R : Langlands.Endoscopy.Global.Realization D}
  {B : CoverDiagram S.twist.star.G} {a : CompatibleChoices B.p}
  {l : CommonLift D S.dualModel a} {b : Choice F R.group.G} (P : RefinedFamily R l b)
  {s : Choice F S.twist.star.G} (w : TorusMatch P.center s)
  {v : Place F} {c : CentralAdjustment (D.localizeStandard v)} (r : l.LocalFactors c)

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso S.twist.star.G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension (settingEmbeddings S)} {W : LocalExtensions F} {C : B.Family hH hψ E W}
  {δ : RationalPoint (AlgebraicClosure F) S.twist.star.G} {δ' : RationalPoint (AlgebraicClosure F) H}
  (d : ReferenceLift C s δ δ') (hW : W.IsCanonical)
  (p : LocalReference w (settingEmbeddings S) v δ δ')

variable [IsAffineHom (completedReductivePair B.groupPair v).G.X.hom]
  [LocallyOfFiniteType (completedReductivePair B.groupPair v).G.X.hom]
  [IsAffineHom (completedReductivePair P.center.pair v).G.X.hom]
  [LocallyOfFiniteType (completedReductivePair P.center.pair v).G.X.hom]
  [IsAffineHom (completedReductivePair P.center.pair v).Gbar.X.hom]
  (dG : GaloisPinningData (Completion v) (AlgebraicClosure (Completion v))
    (completedReductivePair B.groupPair v).G)
  (dH : GaloisPinningData (Completion v) (AlgebraicClosure (Completion v))
    (completedReductivePair P.center.pair v).G)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (ha : IsAdmissibleEmbedding dG dH ℓ (atCompletion v s.inclusion)
    (atCompletion v b.inclusion) (completionMap v w.u.inv))
  (Δ : affinePoints (completedReductivePair P.center.pair v).G
    (CommAlgCat.of (Completion v) (Completion v)) →
    affinePoints (completedReductivePair B.groupPair v).G
      (CommAlgCat.of (Completion v) (Completion v)) → ℂ)

local notation "X" => completedReductivePair B.groupPair v
local notation "Y" => completedReductivePair P.center.pair v
local notation "hX" => completedReductivePair_valid B.groupPair v B.groupPair_valid
local notation "hY" => completedReductivePair_valid P.center.pair v P.center.valid
local notation "U" => B.groupTorusPair s
local notation "hU" => B.groupTorusPair_valid s
local notation "iv" => Choice.inclusion (completedChoice v s)
local notation "jv" => Choice.inclusion (completedChoice v b)
local notation "δv" => rationalAtPlace (settingEmbeddings S) v δ
local notation "cls" => B.projectedClass s C.maps v (RigidH1.mk E d.cocycle)
local notation "pair" => torusPlacePairing hW hU v cls (P.matchedPoint w r)

/-- Multiply the quasi-split evaluation by the inverse pairing of the
projected reference class with the transported refinement. -/
def referenceValue (z : ℂ) : ℂ :=
  z * (((pair)⁻¹ : ℂˣ) : ℂ)

include ha

/-- The projected class and the transported point give exactly the two
terms of the local rigid factor for the specified torus identification. -/
theorem isRigidFactorTerms :
    IsRigidFactorTerms (localTorusFamily hW v) levelProj_surjective_of_isSepClosed
      X hX dG Y hY dH ℓ (P.refinement r) (B.localTwist hH hψ C v) Δ p.endoscopicPoint p.innerPoint
      (Δ p.endoscopicPoint p.originalPoint) pair := by
  have hi : IsMaximalTorus iv := (completedChoice v s).isMaximal
  have hj : IsMaximalTorus jv := (completedChoice v b).isMaximal
  have hf : IsIso (completionMap v w.u.inv) := by unfold completionMap; infer_instance
  have hz : (completedPair U v).z ≫ iv = (X).z := LocalReference.center_square
  let κ := centralizerMap δv iv p.centralizer
  have hσ := centralizerMap_smul δv iv p.centralizer
  have hZ := centralizerMap_center δv iv p.centralizer hz
  exact ⟨p.originalPoint, δv, d.atPlace v, completedPair U v, (hU).local v, Iso.refl _,
    iv, (completedChoice v b).torus, jv, completionMap v w.u.inv, p.torusPoint,
    κ, hσ, hZ, cls, w.quotientInclusion v, P.matchedPoint w r,
    p.original, p.inner, hi, hj, hf, ha, hz.trans (Category.id_comp _).symm, rfl, rfl,
    centralizerMap_bijective δv iv p.centralizer hi, fun _ => rfl,
    d.map_projectedClass v levelProj_surjective_of_isSepClosed κ hσ hZ (fun _ => rfl),
    w.quotientInclusion_square v, P.matchedPoint_transported w r, rfl, rfl⟩

/-- The inverse-pairing normalization of the local factor. -/
theorem isRigidFactorValue :
    IsRigidFactorValue (localTorusFamily hW v) levelProj_surjective_of_isSepClosed
      X hX dG Y hY dH ℓ (P.refinement r) (B.localTwist hH hψ C v) Δ p.endoscopicPoint p.innerPoint
      (P.referenceValue w r d hW (Δ p.endoscopicPoint p.originalPoint)) :=
  ⟨_, _, P.isRigidFactorTerms w r d hW p dG dH ℓ ha Δ, rfl⟩

end Langlands.Endoscopy.Rigid.Global.RefinedFamily
