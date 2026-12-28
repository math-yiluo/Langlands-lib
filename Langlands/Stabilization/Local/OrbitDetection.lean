import Langlands.Stabilization.Local.CentreHeights
import Langlands.Stabilization.Local.WeightedPadic.TraceOrbits
import Langlands.Stabilization.Local.Weighted.HeightLatticeStatement

/-! # Detection on one height by finitely many tempered traces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.OrbitDetection

open GroupScheme Endoscopy.SimultaneousTransfer Weighted WeightedPadic HarmonicAnalysis
open BaseChange EpsilonBound PadicTraceBound Hecke.TestFunction
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}

/-- Decomposition of individual tempered characters into unitary traces
with scalar action of the fixed split centre. -/
def ScalarSpan (A : TwistedSplitComponent M.α) (E : Set (Unitary.{u} M)) : Prop :=
  ∀ τ : TemperedOmega.{u} M, τ.trace ∈ Submodule.span ℂ
    {T : Distribution (rationalPoints M.G) | ∃ π ∈ E, (∃ χ, Acts A χ π) ∧
      T = π.trace.comp M.tests.classOf}

/-- Proper induction kills the kernel of the normalized constant term,
including after translation of the test by the fixed split centre. -/
def ProperInduction (laws : DescentLaws.{0}) (A : TwistedSplitComponent M.α)
    {n : ℕ} {e : HeightImage M.α ≃+ Weighted.heightLattice n} (O : TraceOrbits.{u,0} e) : Prop :=
  ∀ j, let R := O.source j
    R.Q.L.IsProper → ∀ i ν (a : rationalPoints A.A.toGrp)
      (ψ : SchwartzBruhat (rationalPoints M.G)),
      R.Q.constant laws (M.tests.classOf ψ) = 0 →
      twistedDistribution M.D.dg ((R.action i).ρ ν) ((R.action i).admissible ν)
        ((R.action i).origin ν) (leftTranslate (rationalPoints.map A.i a) ψ) = 0

/-- Use virtual inducing orbits and the tempered kernel criterion to
construct the detecting sets, then lift the epsilon class. -/
def Statement : Prop :=
  HeightLatticeLaws → TemperedTraceStatement.{u,0} → TraceOrbitsStatement.{u,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}
    (laws : DescentLaws.{0}) (A : TwistedSplitComponent M.α) (E : Set (Unitary.{u} M)),
    AdmissibleCharacter M → ScalarSpan A E →
    (∀ {n : ℕ} {e : HeightImage M.α ≃+ Weighted.heightLattice n} (O : TraceOrbits.{u,0} e),
      ProperInduction laws A O) →
    EpsilonLift.Detects A E ∧
    (CentreHeights.Statement → EpsilonLift.Statement.{u} → EpsilonBound.Statement.{u} →
      HeightChart.AlmostCompactStatement.{0,0} →
      ∀ {G : SourceSpace F} {t : LocalTriplet G} {L : SourceLevi G M}
        (C : ComparisonInputs t L) {Z : Type} [TopologicalSpace Z] (B : Twisted.Coordinates G Z)
        (f : Twisted.tests t B.P.value),
        let q := Twisted.epsilon C B f
        Cuspidal q → Schwartz.IsSchwartzClass (sourceChart M) (Unitary.trace '' E) q →
        ∃ g : (twistedHeight M.α).ac, (sourceChart M).almost.classOf g = q ∧
          Integrable g.val Measure.haar)

end Langlands.Stabilization.Local.OrbitDetection
