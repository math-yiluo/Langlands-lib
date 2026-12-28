import Langlands.Stabilization.Geometric.LeviConstantHecke
import Langlands.Stabilization.Geometric.UnipotentRadicalScaleTest

/-! # Unipotent induction from the normalized parabolic average -/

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

/-- The actual normalized parabolic average gives a positive induction
matrix on the measured rational unipotent rows and a linear pullback
into the identity part. No adjoint identity for the prescribed rows of
`I` is required. -/
def UnipotentOrbitalPullbackStatement : Prop :=
  UnipotentRadicalScaleTestStatement.{u,v,w,r} →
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
    let i := fun y => (Q.P.rep y).i
    let j := I.targetIndex Q.P
    let J := fun y => ↥(UnipotentIndices A.G A.V (j y))
    let R := fun y => P.componentRatios (j y) unipotentBounded
    let label := fun y => P.componentLabel (j y)
    let V := fun y (f : A.T.space) => (Q.P.measure y).eval (D.value (i y) hr f)
    let O := fun b (f : A.T.space) => OrbitalLift.value (P.P.measure b) f
    ∃ a : H → B → ℝ≥0,
      (∀ y b, b ∉ Set.range (label y) → a y b = 0) ∧
      (∀ y (d : J y), a y (label y d) ≠ 0 ↔ (D.parabolic Q y hr).induced
        {x | IsConj ((R y).lifts.rep d).heightPoint x} ≠ 0) ∧
      (∀ y, ∃ b, a y b ≠ 0) ∧
      (∀ z : H → B → ℂ, (∀ y f, V y f = ∑ b, z y b * O b f) ↔
        z = fun y b => ((a y b : ℝ) : ℂ)) ∧
      ∀ p, A.ζ.IsUnipotentPart A.V p →
        ∃! L : (H → ℂ) →ₗ[ℂ] A.D.U p,
          (∀ w f, (L w).val f = ∑ y, w y * V y f) ∧
          (∀ w e, (A.D.A p).repr (L w) e =
            ∑ y, w y * ∑ b, ((a y b : ℝ) : ℂ) * P.P.coord ⟨p,e⟩ b) ∧
          (∀ w : H → ℝ≥0, L (fun y => ((w y : ℝ) : ℂ)) = 0 ↔ w = 0) ∧
          ∀ C : A.T.space →ₗ[ℂ] I.M.T.space, D.RepresentsOn hr Set.univ C →
            ∀ w f, (L w).val f = ∑ y, w y * OrbitalLift.value (Q.P.measure y) (C f)

end Langlands.Stabilization.Geometric
