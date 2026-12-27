import Langlands.Stabilization.Local.EpsilonBound

/-! # Integrable representatives of the finite-place epsilon class -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.EpsilonLift

open GroupScheme Endoscopy.SimultaneousTransfer Weighted BaseChange HarmonicAnalysis
open PadicTraceBound HarishChandraSchwartz EpsilonBound
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F}

/-- Representatives for the realized heights modulo translations by the fixed split centre. -/
def FiniteHeights (A : TwistedSplitComponent M.α) : Prop :=
  ∃ s : Finset (HeightImage M.α), ∀ y : HeightImage M.α,
    ∃ r : s, ∃ a : rationalPoints A.A.toGrp,
      y = (twistedHeight M.α).height (rationalPoints.map A.i a) + r.val

/-- Span of translates of compact cuspidal tests of a given level. -/
def space (A : TwistedSplitComponent M.α) (K : CompactOpenSubgroup (rationalPoints M.G)) :
    Submodule ℂ (SchwartzBruhat (rationalPoints M.G)) :=
  Submodule.span ℂ {φ | ∃ (a : rationalPoints A.A.toGrp) (ψ : SchwartzBruhat (rationalPoints M.G)),
    IsBiInvariant K.toSubgroup ψ.val ∧
    (∀ {N : SourceSpace F} (R : SourceLevi M N), R.L.IsProper →
      ∀ p : R.L.regular, M.tests.eval (R.L.ambient p) (M.tests.classOf ψ) = 0) ∧
    φ = Hecke.TestFunction.leftTranslate (rationalPoints.map A.i a) ψ}

/-- A finite set of scalar-central unitary traces detects the orbital class on
one height at a time. The detecting set can depend on the level. -/
def Detects (A : TwistedSplitComponent M.α) (E : Set (Unitary.{u} M)) : Prop :=
  ∀ K : CompactOpenSubgroup (rationalPoints M.G), ∃ S : Finset (Unitary.{u} M),
    (∀ π ∈ S, π ∈ E ∧ ∃ χ, Acts A χ π) ∧
    ∀ (y : HeightImage M.α) (φ : SchwartzBruhat (rationalPoints M.G)), φ ∈ space A K →
      (∀ x, (twistedHeight M.α).height x ≠ y → φ.val x = 0) →
      (∀ π ∈ S, π.trace (M.tests.classOf φ) = 0) → M.tests.classOf φ = 0

/-- Finite trace detection and summability of the individual height coefficients
allow one to lift epsilon to a single integrable almost compact function. -/
def Statement : Prop :=
  EpsilonBound.Statement.{u} → HeightChart.AlmostCompactStatement.{0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
    {Z : Type} [TopologicalSpace Z] (B : Twisted.Coordinates G Z)
    (f : Twisted.tests t B.P.value) (A : TwistedSplitComponent M.α) (E : Set (Unitary.{u} M)),
    let q := Twisted.epsilon C B f
    Countable (HeightImage M.α) → FiniteHeights A → Detects A E → Cuspidal q →
    Schwartz.IsSchwartzClass (sourceChart M) (Unitary.trace '' E) q →
    ∃ g : (twistedHeight M.α).ac, (sourceChart M).almost.classOf g = q ∧
      Integrable g.val Measure.haar

end Langlands.Stabilization.Local.EpsilonLift
