import Langlands.Stabilization.Geometric.UnipotentAdjointMeasures
import Langlands.Stabilization.Geometric.UnipotentRadicalDetection

/-! # Testing the radical Haar scale on a unipotent orbital row -/

noncomputable section

open Langlands.Global MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj Classical NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests Descent
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel

/-- For fixed parabolics and compact factors, one test detects the radical
scale in a specified Levi component. Realizing the prescribed induction
requires both a kernel condition and the resulting finite list of values. -/
def UnipotentRadicalScaleTestStatement : Prop :=
  UnipotentAdjointMeasuresStatement.{u,v,w,r} → UnipotentRadicalDetectionStatement.{u,v,w,r} →
  UnipotentRadicalSupportStatement.{u,v,w,r,u} → ConjugacyMeasureStatement.{u} →
  OrbitalMeasureExpansionStatement.{u,u,u} → ParabolicConjugacyMeasureStatement.{u} →
  UnipotentInterpolationStatement.{u,u,u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} {B H : Type u} [Fintype B] [Fintype H]
    (P : UnipotentSeries A.D B) (Q : UnipotentSeries I.M.D H)
    (D : I.Integration) (hr : UnipotentRadicalCellsStatement.{u}),
    A.G.UnipotentRepresentatives A.V → I.M.T.ApproximatesSmooth →
    (∀ g : I.M.T.space, SmoothOnDomain I.M.Z I.M.V g.val ∧ CompactSupportMod I.M.Z I.M.V g.val) →
    ∀ y : H,
    let i := (Q.P.rep y).i
    let index := I.M.D.orbital (Q.P.rep y).orbitalClass
    let row := fun f : A.T.space => (Q.P.ratio y : ℂ) * (∑ᶠ p, (I.indΓ index p).val f)
    let J := ↥(UnipotentIndices A.G A.V (I.targetIndex Q.P y))
    let R := P.componentRatios (I.targetIndex Q.P y) unipotentBounded
    let O := fun (d : J) (f : A.T.space) => OrbitalLift.value (R.measure d) f
    let V := fun (E : I.Integration) (f : A.T.space) => (Q.P.measure y).eval (E.value i hr f)
    let ρ := (D.parabolic Q y hr).induced
    ρ ≠ 0 ∧ ∃ (t : J → A.T.space) (c : J → ℝ≥0) (b : J),
      (∀ d e : J, O e (t d) = if e = d then 1 else 0) ∧
      (∀ d, V D (t d) = ((c d : ℝ) : ℂ)) ∧ c b ≠ 0 ∧
      (∀ d, c d ≠ 0 ↔ ρ {a | IsConj (R.lifts.rep d).heightPoint a} ≠ 0) ∧
      ∀ (eu : ∀ k, Measure ((D.R k).radicalGroup A.Z A.V)) (hu : ∀ k, (eu k).IsHaarMeasure),
        let E : I.Integration := { D with du := eu, haarU := hu }
        letI := D.haarU i
        letI := hu i
        let a := haarScalarFactor (eu i) (D.du i)
        (E.parabolic Q y hr).induced = a • ρ ∧
        (∀ f, V E f = a • V D f) ∧
        (V E (t b) = V D (t b) ↔ eu i = D.du i) ∧
        ((∃ N : I.RadicalMeasure Q.P y, N.measure = (E.parabolic Q y hr).induced) ↔
          (∀ f, (∀ d, O d f = 0) → row f = 0) ∧
          ∀ d, row (t d) = a • ((c d : ℝ) : ℂ))

end Langlands.Stabilization.Geometric
