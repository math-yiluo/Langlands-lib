import Langlands.Stabilization.Geometric.UnipotentComponentKernel
import Langlands.Stabilization.Geometric.UnipotentRadicalScaleTest

/-! # Simultaneous normalization of the radical measures for a Levi -/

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

/-- Compare the orbital matrix to the measured parabolic coefficients.
The identity label fixes the only possible radical scale in each component. -/
def UnipotentRadicalScaleMatrixStatement : Prop :=
  UnipotentComponentKernelStatement.{u,v,w,r} → UnipotentRadicalScaleTestStatement.{u,v,w,r} →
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
    I.SemisimpleSupport →
    let i := fun y => (Q.P.rep y).i
    let j := I.targetIndex Q.P
    let J := fun y => ↥(UnipotentIndices A.G A.V (j y))
    let R := fun y => P.componentRatios (j y) unipotentBounded
    let O := fun y (d : J y) (f : A.T.space) => OrbitalLift.value ((R y).measure d) f
    let label := fun y => P.componentLabel (j y)
    let index := fun y (d : J y) => A.D.orbital (P.P.rep (label y d)).orbitalClass
    let support := ∀ y, ∀ e ∈ A.D.Γunip, e ∉ Set.range (index y) →
      I.resΓ e (I.M.D.orbital (Q.P.rep y).orbitalClass) = 0
    let entry := fun y (d : J y) => I.seriesMatrix P Q y (label y d)
    let realizes := fun (eu : ∀ k, Measure ((D.R k).radicalGroup A.Z A.V)) =>
      ∃ hu : ∀ k, (eu k).IsHaarMeasure,
        let E : I.Integration := { D with du := eu, haarU := hu }
        ∀ y, ∃ N : I.RadicalMeasure Q.P y, N.measure = (E.parabolic Q y hr).induced
    ∃ (s : I.M.G.Index → H) (t : ∀ y, J y → A.T.space) (c : ∀ y, J y → ℝ≥0) (b : ∀ y, J y),
      (∀ k, (Q.P.rep (s k)).unipotentFactorClass =
        ⟨k,ConjClasses.mk (I.M.G.rationalAt I.M.V k 1)⟩) ∧
      (∀ y d e, O y e (t y d) = if e = d then 1 else 0) ∧
      (∀ y d, (Q.P.measure y).eval (D.value (i y) hr (t y d)) = ((c y d : ℝ) : ℂ)) ∧
      (∀ y, c y (b y) ≠ 0) ∧
      (∀ y d, c y d ≠ 0 ↔ (D.parabolic Q y hr).induced
        {a | IsConj ((R y).lifts.rep d).heightPoint a} ≠ 0) ∧
      let q := fun k => entry (s k) (b (s k)) / ((c (s k) (b (s k)) : ℝ) : ℂ)
      let compatible := support ∧ (∀ k, 0 < (q k).re ∧ (q k).im = 0) ∧
        ∀ y d, entry y d = q (i y) * ((c y d : ℝ) : ℂ)
      (∀ eu, realizes eu ↔ compatible ∧ eu = fun k => (q k).re.toNNReal • D.du k) ∧
      ((∃! eu, realizes eu) ↔ compatible)

end Langlands.Stabilization.Geometric
