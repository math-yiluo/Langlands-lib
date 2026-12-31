import Langlands.Endoscopy.Rigid.Global.RationalReference
import Langlands.Endoscopy.Rigid.IntrinsicIndependenceProof

/-! # Uniqueness of corrected values at a strongly regular reference pair -/


noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.RefinedFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data CoverDiagram
open GroupScheme.GaloisPointComparison TransferFactor
open Stabilization.Elliptic Stabilization.StandardModel
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {S : Langlands.Endoscopy.Global.Setting F}
  {D : S.Datum} {R : Langlands.Endoscopy.Global.Realization D}
  {B : CoverDiagram S.twist.star.G} {a : CompatibleChoices B.p}
  {l : CommonLift D S.dualModel a} {b : Choice F R.group.G} (P : RefinedFamily R l b)
  {s : Choice F S.twist.star.G} (w : TorusMatch P.center s)
  (t : rationalPoints b.torus.toGrp)

local notation "K" => AlgebraicClosure F
local notation "ι" => settingEmbeddings S

variable (v : Place F)

local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)
local notation "Av" => CommAlgCat.of (Completion v) (Completion v)
local notation "X" => completedReductivePair B.groupPair v
local notation "Y" => completedReductivePair P.center.pair v
local notation "hX" => completedReductivePair_valid B.groupPair v B.groupPair_valid
local notation "hY" => completedReductivePair_valid P.center.pair v P.center.valid

variable {P w v} (A : P.FactorInput w v)
variable {H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso S.twist.star.G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension (settingEmbeddings S)} {W : LocalExtensions F}
  (C : B.Family hH hψ E W) (hW : W.IsCanonical) (x : rationalPoints H)
  {c : CentralAdjustment (D.localizeStandard v)} (r : l.LocalFactors c)

local notation "γ" => rationalPoints.map b.inclusion t
local notation "δ" => w.originalSection t
local notation "M₀" => ComplexGL S.galoisL.n

/-- A realization of the adjusted local datum on the given pinnings,
using the Weil projection and the refinement coming from the global lift. -/
structure FactorInput.Pinning where
  jG : letI := (hX).reductive.isAffineHom
       letI := (hX).reductive.smooth
       PinnedDualTorus A.dG →* M₀
  xG : letI := (hX).reductive.isAffineHom
       letI := (hX).reductive.smooth
       A.dG.rootIndex → Multiplicative ℂ →* M₀
  jH : letI := (hY).reductive.isAffineHom
       letI := (hY).reductive.smooth
       PinnedDualTorus A.dH →* M₀
  xH : letI := (hY).reductive.isAffineHom
       letI := (hY).reductive.smooth
       A.dH.rootIndex → Multiplicative ℂ →* M₀
  s₀ : S.Wv v → M₀
  sH : S.Wv v → M₀
  pinned : letI := (hX).reductive.isAffineHom
           letI := (hY).reductive.isAffineHom
           letI := (hX).reductive.smooth
           letI := (hY).reductive.smooth
           IsPinnedRigidDatum (c.datum
             (((centerSemisimple_of_model B.cover.isConnectedReductive S.dualModel).weilPullback
               S.projection.toMonoidHom).weilPullback (S.localization v).toMonoidHom))
             (settingProjection S v).toMonoidHom
             X A.dG jG xG Y hY A.dH jH xH A.ℓ (Iso.refl _) (P.refinement r) s₀ sH

/-- The ordinary stable-conjugacy law for the input factor at this refinement. -/
def FactorInput.Stable : Prop :=
  letI := (hX).reductive.isAffineHom
  letI := (hY).reductive.isAffineHom
  letI := (hY).reductive_bar.isAffineHom
  letI := (hX).reductive.smooth
  letI := (hY).reductive.smooth
  IsRigidStableFactor (localTorusFamily hW v) levelProj_surjective_of_isSepClosed
    X hX A.dG Y hY A.dH A.ℓ (P.refinement r) A.Δ

variable {C x} (d : ReferenceLift C s (sectionPoint (AlgebraicClosure F) (w.originalSection t))
  (sectionPoint (AlgebraicClosure F) x))

include d in
theorem FactorInput.strongMatch
    (hs : Rigid.pointCentralizer (sectionPoint K δ).val ≤ pointSubgroup K s.inclusion)
    (hb : Rigid.pointCentralizer (sectionPoint K γ).val ≤ pointSubgroup K b.inclusion) :
    letI := (hX).reductive.isAffineHom
    letI := (hY).reductive.isAffineHom
    letI := (hX).reductive.smooth
    letI := (hY).reductive.smooth
    IsStrongRigidMatch A.dG A.dH A.ℓ (isoPoints (B.localTwist hH hψ C v).iso).symm
      (sectionAtPlace γ v) (sectionAtPlace x v) := by
  have hG := B.cover.isConnectedReductive.isAffineHom
  have hG' := B.cover.isConnectedReductive.smooth
  have hR := R.group.reductive.isAffineHom
  have hR' := R.group.reductive.smooth
  have h1 := sectionAtPlace_centralizer (δ) ι v s.inclusion s.isMaximal.2.1 hs
  have h2 := sectionAtPlace_centralizer (γ) ι v b.inclusion b.isMaximal.2.1 hb
  rw [sectionAtPlace_extend] at h1 h2
  have hf : IsIso (completionMap v w.u.inv) := by unfold completionMap; infer_instance
  let g := localizePoint ι v S.twist.star.G
    (B.sc.affinePointsTarget B.toGroup (CommAlgCat.of F K) d.conj)
  refine ⟨(completedChoice v s).torus, (completedChoice v b).torus, (completedChoice v s).inclusion,
    (completedChoice v b).inclusion, completionMap v w.u.inv, sectionAtPlace t v, g⁻¹,
    (completedChoice v s).isMaximal, (completedChoice v b).isMaximal, hf, A.admissible,
    (sectionAtPlace_map t v b.inclusion).symm, h2.symm, ?_⟩
  have ho := w.referenceAtPlace_original t x ι v hs
  have he : isoPoints (B.localTwist hH hψ C v).iso
      (g * (rationalAtPlace ι v (sectionPoint K δ)).val * g⁻¹) =
        (rationalAtPlace ι v (sectionPoint K x)).val := d.conj_eq_atPlace v
  rw [sectionAtPlace_extend, sectionAtPlace_extend] at he
  change g⁻¹ * (isoPoints (B.localTwist hH hψ C v).iso).symm
    (GaloisPoint.extend L M (baseChanged F L H) (sectionAtPlace x v)) * (g⁻¹)⁻¹ =
      GaloisPoint.extend L M _ (w.referenceAtPlace t x ι v hs).originalPoint ∧
    pointSubgroup M (atCompletion v s.inclusion) = Rigid.pointCentralizer
      (GaloisPoint.extend L M _ (w.referenceAtPlace t x ι v hs).originalPoint)
  rw [ho, GaloisPoint.extend, ← he, MulEquiv.symm_apply_apply, inv_inv]
  exact ⟨by group; rfl, h1.symm⟩

variable (hs : Rigid.pointCentralizer (sectionPoint (AlgebraicClosure F)
    (w.originalSection t)).val ≤ pointSubgroup (AlgebraicClosure F) s.inclusion)
  (hb : Rigid.pointCentralizer (sectionPoint (AlgebraicClosure F)
    (rationalPoints.map b.inclusion t)).val ≤ pointSubgroup (AlgebraicClosure F) b.inclusion)
  (J : A.Pinning r) (hΔ : A.Stable hW r)

include hs hb J hΔ in
theorem FactorInput.corrected_eq {z : ℂ} (hz : A.IsValue t C hW x r z) :
    (correctionAt (s := s) C hW r : ℂ) * z =
      P.correctedReferenceValue w r d hW (A.eval t) := by
  have := (hX).reductive.isAffineHom
  have := (hY).reductive.isAffineHom
  have := (hY).reductive_bar.isAffineHom
  have := (hX).reductive.smooth
  have := (hY).reductive.smooth
  have he := rigidFactorIntrinsicIndependence L M (placeInvariant v)
    (isLocalInvariant_placeInvariant v) (W v) (hW v) (localTorusFamily hW v)
    (localTorusFamily_spec hW v) levelProj_surjective_of_isSepClosed
    (S.Wv v) ((S.galoisL.weilPullback S.projection.toMonoidHom).weilPullback
      (S.localization v).toMonoidHom)
    (c.datum (((centerSemisimple_of_model B.cover.isConnectedReductive S.dualModel).weilPullback
      S.projection.toMonoidHom).weilPullback (S.localization v).toMonoidHom))
    (settingProjection S v).toMonoidHom X hX A.dG J.jG J.xG
    Y hY A.dH J.jH J.xH A.ℓ (Iso.refl _) (P.refinement r) J.s₀ J.sH J.pinned A.Δ hΔ
    (B.localTwist hH hψ C v) (sectionAtPlace γ v) (sectionAtPlace x v) _ _
    (A.strongMatch t d hs hb) hz (A.isValue_reference t hW r hs d)
  rw [he]
  rfl

include d hs hb J hΔ in
/-- Independence of both the local correction choices and the witnesses
used to evaluate the rigid factor. -/
theorem FactorInput.corrected_congr {c' : CentralAdjustment (D.localizeStandard v)}
    (r' : l.LocalFactors c') (J' : A.Pinning r') (hΔ' : A.Stable hW r')
    {z z' : ℂ} (hz : A.IsValue t C hW x r z) (hz' : A.IsValue t C hW x r' z') :
    (correctionAt (s := s) C hW r : ℂ) * z =
      (correctionAt (s := s) C hW r' : ℂ) * z' := by
  rw [A.corrected_eq t hW r d hs hb J hΔ hz, A.corrected_eq t hW r' d hs hb J' hΔ' hz']
  exact P.correctedReferenceValue_congr w r d hW r' _

end Langlands.Endoscopy.Rigid.Global.RefinedFamily
