import Langlands.Stabilization.Local.TwistedCuspidal
import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellation

/-! # Descent of the weighted defect on induced distributions -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.Twisted

set_option autoImplicit false

universe z

namespace Langlands.Stabilization.Ordinary.Local

/-- Sum the individual induction formulas, subtract ordinary descent, and
use comparison on the proper ambient terms to kill the induced defect. -/
def InducedDefectDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M R : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {P : ComparisonDomain} {U : SourceLevi M R} {K : SourceLevi X R} {E : LeviTransfers K}
    {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Λ : Type} [Fintype Λ] (T : InducedRows C P U K E V Λ), ∀ γ ∈ sourceGeom R,
    T.c.dualMap γ ∈ sourceGeom M ∧
    weightedDefect C (T.c.dualMap γ) = ∑ l, (descentD T.aG T.aR T.aM (T.aL l) : ℂ) •
      (T.f l).dualMap (weightedDefect (T.row l) γ) ∧
    (LocalInductionHypotheses (ComparisonAssertion P) t L → weightedDefect C (T.c.dualMap γ) = 0)

end Langlands.Stabilization.Ordinary.Local
