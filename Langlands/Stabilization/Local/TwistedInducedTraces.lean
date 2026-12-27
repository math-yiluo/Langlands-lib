import Langlands.Stabilization.Local.TwistedHaarEpsilon
import Langlands.Stabilization.Local.TwistedEllipticQuotient

/-! # Proper induction in the cuspidal trace comparison -/

noncomputable section
open CategoryTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis BaseChange PadicTraceBound Schwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe u

def TwistedInducedTracesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} (C : ComparisonInputs t L)
    (I : ComparisonDomain) (laws : DescentLaws.{0}), DescentCoverage C I →
    let Z := inducedForms C I
    Z = EpsilonBound.induced M laws ∧
    (∀ q : (sourceChart M).almost.Q, EpsilonBound.Cuspidal (M := M) q ↔
      ∀ δ ∈ Z, classCoefficient (sourceChart M) δ q = 0) ∧
    ∀ (A : TwistedSplitComponent M.α) (U : Set (rationalPoints A.A.toGrp →* Circle))
      (Ω E : Set (Unitary.{u} M)), EpsilonBound.Reduction laws A U Ω E →
      (Submodule.span ℂ (Unitary.trace '' (Ω ∪ E)) ⊔ Z =
        Submodule.span ℂ (Unitary.trace '' E) ⊔ Z) ∧
      ∀ π ∈ Ω, ∃ ρ ∈ E, ∃ z : ℂ, ‖z‖ = 1 ∧
        ∀ q : (sourceChart M).almost.Q, EpsilonBound.Cuspidal (M := M) q →
          classCoefficient (sourceChart M) π.trace q =
            z • classCoefficient (sourceChart M) ρ.trace q ∧
          π.almost q = z • ρ.almost q

end Langlands.Stabilization.Local.Twisted
