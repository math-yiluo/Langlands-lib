import Langlands.Stabilization.Local.PadicInduction
import Langlands.Stabilization.Local.PadicKey
import Langlands.Stabilization.Local.TwistedCuspidal
import Langlands.Stabilization.Local.Weighted.Expansions.RegularSpanning

/-! # Reduction to elliptic representatives with regular induction, MW X.3.5 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.RegularDescent

open GroupScheme Endoscopy.SimultaneousTransfer Weighted PadicInduction
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

structure Inputs : Prop where
  supports : SourceStabilityLaws.{0}
  induction : PadicInduction.Statement
  spanning : Weighted.Expansions.RegularSpanningStatement.{0}
  geometry : DescentGeometryLaws.{0,0}
  transfer : EndoscopicInductionLaws.{0,0,0,0,0,0,0}

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
  {t : LocalTriplet G} {L : SourceLevi G M}

/-- A representative coming from a proper Levi of `M`, with both descent
formulas in common coordinates. An ambient isomorphism preserves the split space. -/
def FromProper (P : ComparisonDomain) (C : ComparisonInputs t L) (q : L.L.regular) : Prop :=
  ∃ (R : SourceSpace F) (U : SourceLevi M R) (K : SourceLevi G R) (E : LeviTransfers K)
    (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (Λ : Type) (_ : Fintype Λ) (T : Twisted.InducedRows C P U K E V Λ) (r : U.L.regular),
    (¬ IsIso (U.L.levi ≫ U.L.incl)) ∧ U.L.ambient r = q.val ∧
    ∀ l, IsIso ((T.upper l).L.levi ≫ (T.upper l).L.incl) → T.aL l = T.aG

/-- The representatives retained in `S` and the representatives reached by
proper descent meet every ambient strongly regular rational orbit in `M`. -/
def Covers (P : ComparisonDomain) (C : ComparisonInputs t L) (S : Set L.L.regular) : Prop :=
  ∀ p : L.L.regular, ∃ q : L.L.regular,
    (rationalTwist M.α).IsConjugate ⊤ p.val.val q.val.val ∧ (q ∈ S ∨ FromProper P C q)

/-- Reduction for a single test, followed by the Haar-line comparison
on all regular distributions when the retained tests agree for every `f`. -/
def Statement : Prop :=
  Inputs → ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    {t : LocalTriplet G} {L : SourceLevi G M} (P : ComparisonDomain)
    (C : ComparisonInputs t L) (S : Set L.L.regular) (_laws : DescentLaws.{0}),
    (∀ g, ‖(M.D.ω g : ℂ)‖ = 1) → Proper (RegularAssertion P) G → Covers P C S →
    let onReps := fun f => ∀ a : ↥S,
      C.invariant.integral (M.tests.eval a.val.val) f -
        C.E.integral C.stable (M.tests.eval a.val.val) f = 0
    (∀ f, PadicKey.Agrees C f ↔ onReps f) ∧
    (EndoscopicWeightedIdentityRegular C ↔ ∀ f, onReps f)

end Langlands.Stabilization.Local.RegularDescent

#check Langlands.Stabilization.Local.RegularDescent.Statement
