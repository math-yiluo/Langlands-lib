import Langlands.Stabilization.Local.Weighted.MeasuredRecursionStatement
import Langlands.Stabilization.Local.Weighted.EquisingularRecoveryStatement
import Langlands.Stabilization.Local.Weighted.LeviLocalityStatement

/-! # Local test representation at a measured equisingular orbit -/

noncomputable section
open Classical MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open GMFamily TraceFormula.Local HarmonicAnalysis QuotientIntegration Twisted PerturbedRows
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm WeightedPadic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

/-- The local representation step with measured generators, the modified limit,
and the spectral proper terms. -/
def MeasuredLocalityLaws : Prop :=
  PaleyWienerRealizationStatement.{0,0,0,0,0,0,0,0} →
  WeightedCharacterPhiStatement.{0,0,0,0,0,0} → HeightCoordinatesStatement.{0,0,0,0,0,0} →
  EquisingularCriterionStatement.{0,w,w} → EquisingularSupportStatement.{0,w,w} →
  ArthurRegularityStatement.{0,w} → ArthurRecoveryStatement.{0,w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D)
    (g : N) (R : ProperRows (L g)) (n : OrbitMeasure (G g).D.dg (leviImage (L g)))
    [SFinite n.ν], P.Presentation →
    MeasurePreserving (L g).L.chart.i.toMonoidHom.rangeRestrict M.D.dg n.dh →
    ∃ h : R.Realized, ∀ (hd : R.Descends h (P.weighted g))
      (U : ∀ k, InvariantInputs (R.levis k).lower) (p : rationalPoints M.G) (r : ℂ),
    (∀ᶠ y in 𝓝 p, let A := D.A y g
      (∃ B : PointCentralizer (G g).α (A.D.A.point y),
        A.D.A.EquisingularAt B ∧ neutralPoints B.i = A.D.stabilizer A.C) ∧
      (D.Q y g).roots = ∅ ∧
      (sqrtDiscriminant (G g).α (A.D.A.point A.jordan.s) : ℂ) =
        r * sqrtDiscriminant M.α A.jordan.s ∧
      ∀ x, arthurWeight volume (fun S => -A.D.A.height S x) =
        arthurWeight volume (fun S => -(D.A p g).D.A.height S x)) →
    (∀ k, ExtendsWeighted (sourceChart (R.levis k).Y) (U k).row (R.lower k)) →
    (∀ k, ∀ᶠ y in 𝓝 p, PointHeight (U k) (P.generator y) y) →
    (∀ k (x : (R.levis k).Y.tests.Q), ∃ b : M.tests.Q, ∀ᶠ y in 𝓝 p,
      (U k).integral (P.generator y).val x = (P.generator y).val b) →
    let I := R.inputs h (P.weighted g) hd
    ∃ T : (G g).tests.Q →ₗ[ℂ] M.tests.Q, ∀ x, ∃ f : M.tests.Test,
      M.tests.classOf f = T x ∧ ∃ V ∈ 𝓝 p, IsOpen V ∧
      (∀ y ∈ V, I.integral (P.generator y).val x = (D.A y g).orbital (P.m y g) f) ∧
      ∀ (δ : sourceGeom M) O, Carried (M := M) δ O →
        closure O ⊆ {q | ∃ y ∈ V, q ∈ pointOrbit M y} → I.integral δ.val x = δ.val (T x)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.MeasuredLocalityLaws
