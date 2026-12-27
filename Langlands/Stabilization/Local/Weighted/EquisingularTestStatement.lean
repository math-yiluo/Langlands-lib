import Langlands.Stabilization.Local.Weighted.MeasuredLocalityStatement

/-! # Local test functions from equisingularity at the base point -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open GMFamily TraceFormula.Local HarmonicAnalysis QuotientIntegration Twisted PerturbedRows
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm WeightedPadic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

/-- Local test representation for measured rows with genuine correction root
subgroups and isometrically identified relative height projections. -/
def EquisingularTestLaws : Prop :=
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
      (U : ∀ k, InvariantInputs (R.levis k).lower) (p : rationalPoints M.G)
      (C : PointCentralizer (G g).α ((L g).L.chart.j p)),
    (∃ j : identityComponent C.Z ⟶ M.G,
      j ≫ (L g).L.levi ≫ (L g).L.incl = identityComponentι C.Z ≫ C.i) →
    (∀ᶠ y in 𝓝 p, let A := D.A y g
      let B := D.A p g
      let Q := D.Q y g
      (∀ β ∈ Q.roots, ¬ Q.U β ≤ A.jordan.extensionLevi Q.K) ∧
      ∃ e : ↥(relativeSpace A.R A.a) ≃ₗᵢ[ℝ] ↥(relativeSpace B.R B.a),
        ∀ v, e (A.D.A.project v) = B.D.A.project v) →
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

#check Langlands.Stabilization.Local.Weighted.EquisingularTestLaws
