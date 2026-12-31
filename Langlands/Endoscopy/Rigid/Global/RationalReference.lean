import Langlands.Endoscopy.Rigid.Global.SectionCompletion
import Langlands.Endoscopy.Rigid.Global.ReferenceProduct
import Langlands.Endoscopy.TransferFactor.RootProductStatement

/-! # Rigid local values and the product at a rational pair -/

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

section Local

variable (v : Place F)

local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)
local notation "Av" => CommAlgCat.of (Completion v) (Completion v)
local notation "X" => completedReductivePair B.groupPair v
local notation "Y" => completedReductivePair P.center.pair v
local notation "hX" => completedReductivePair_valid B.groupPair v B.groupPair_valid
local notation "hY" => completedReductivePair_valid P.center.pair v P.center.valid

/-- Pinning and factor inputs for the local comparison. The completed
identification of tori must be admissible for this choice of lattice map. -/
structure FactorInput where
  dG : letI := (hX).reductive.isAffineHom
       GaloisPinningData L M (X).G
  dH : letI := (hY).reductive.isAffineHom
       GaloisPinningData L M (Y).G
  ℓ : letI := (hX).reductive.isAffineHom
      letI := (hY).reductive.isAffineHom
      letI := (hX).reductive.smooth
      letI := (hY).reductive.smooth
      cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus
  admissible : letI := (hX).reductive.isAffineHom
               letI := (hY).reductive.isAffineHom
               letI := (hX).reductive.smooth
               letI := (hY).reductive.smooth
               IsAdmissibleEmbedding dG dH ℓ (atCompletion v s.inclusion)
                 (atCompletion v b.inclusion) (completionMap v w.u.inv)
  Δ : affinePoints (Y).G Av → affinePoints (X).G Av → ℂ

variable {P w v} (A : P.FactorInput w v)

/-- Quasi-split evaluation at the completions of the rational sections. -/
def FactorInput.eval : ℂ :=
  A.Δ (sectionAtPlace (rationalPoints.map b.inclusion t) v) (sectionAtPlace (w.originalSection t) v)

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso S.twist.star.G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension (settingEmbeddings S)} {W : LocalExtensions F}
  (C : B.Family hH hψ E W) (hW : W.IsCanonical) (x : rationalPoints H)
  {c : CentralAdjustment (D.localizeStandard v)} (r : l.LocalFactors c)

/-- The local rigid factor predicate at the rational reference pair. -/
def FactorInput.IsValue (z : ℂ) : Prop :=
  letI := (hX).reductive.isAffineHom
  letI := (hY).reductive.isAffineHom
  letI := (hY).reductive_bar.isAffineHom
  letI := (hX).reductive.smooth
  letI := (hY).reductive.smooth
  IsRigidFactorValue (localTorusFamily hW v) levelProj_surjective_of_isSepClosed
    X hX A.dG Y hY A.dH A.ℓ (P.refinement r) (B.localTwist hH hψ C v) A.Δ
    (sectionAtPlace (rationalPoints.map b.inclusion t) v) (sectionAtPlace x v) z

/-- The correction belonging to precisely the local choices of the refinement. -/
def correctionAt : ℂˣ :=
  B.correction hW C.maps C.lift.val v (B.scFactorAt ι (B.scTori s) a r.parts v)

variable {C x}

theorem FactorInput.isValue_reference
    (hs : Rigid.pointCentralizer (sectionPoint K (w.originalSection t)).val ≤
      pointSubgroup K s.inclusion)
    (d : ReferenceLift C s (sectionPoint K (w.originalSection t)) (sectionPoint K x)) :
    A.IsValue t C hW x r (P.referenceValue w r d hW (A.eval t)) := by
  have := (hX).reductive.isAffineHom
  have := (hY).reductive.isAffineHom
  have := (hY).reductive_bar.isAffineHom
  have := (hX).reductive.smooth
  have := (hY).reductive.smooth
  have h := P.isRigidFactorValue w r d hW (w.referenceAtPlace t x ι v hs)
    A.dG A.dH A.ℓ A.admissible A.Δ
  rw [TorusMatch.referenceAtPlace_endoscopic, TorusMatch.referenceAtPlace_original] at h
  exact h

end Local

variable {H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso S.twist.star.G H (pointTest F (AlgebraicClosure F))}
  {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension (settingEmbeddings S)} {W : LocalExtensions F}
  (C : B.Family hH hψ E W) (hW : W.IsCanonical) (x : rationalPoints H)
  (A : ∀ v, P.FactorInput w v)

/-- One family of corrected reference values works for every local
adjustment and factorization. Its product is the quasi-split product. -/
theorem rationalReference_product
    (hs : Rigid.pointCentralizer (sectionPoint K (w.originalSection t)).val ≤
      pointSubgroup K s.inclusion)
    (hc : ∃ u : S.twist.star.G.affinePoints (CommAlgCat.of F K),
      isoPoints ψ (u * (sectionPoint K (w.originalSection t)).val * u⁻¹) = (sectionPoint K x).val)
    {I : TorusFamily E} (hi : I.Localizes) (hι : CoversQuotients ι)
    (hf : (Function.mulSupport fun v => (A v).eval t).Finite) :
    ∃ f : Place F → ℂ,
      (∀ v (c : CentralAdjustment (D.localizeStandard v)) (r : l.LocalFactors c),
        ∃ z : ℂ, (A v).IsValue t C hW x r z ∧
          f v = (correctionAt (s := s) C hW r : ℂ) * z) ∧
      TransferFactor.Global.HasFiniteProduct f (∏ᶠ v, (A v).eval t) := by
  obtain ⟨d⟩ := referenceLift_nonempty C s hs hc
  let c₀ := fun v => Classical.choice (CentralAdjustment.nonempty (D.localizeStandard v))
  let r₀ := fun v => Classical.choice (l.localFactors_nonempty (c₀ v) B.quotient)
  refine ⟨fun v => P.correctedReferenceValue w (r₀ v) d hW ((A v).eval t), ?_,
    P.correctedReferenceValue_product w d hW hi hι r₀ hf⟩
  intro v c r
  exact ⟨_, (A v).isValue_reference t hW r hs d,
    P.correctedReferenceValue_congr w (r₀ v) d hW r ((A v).eval t)⟩

end Langlands.Endoscopy.Rigid.Global.RefinedFamily
