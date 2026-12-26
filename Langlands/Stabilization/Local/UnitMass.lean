import Langlands.Stabilization.Local.Weighted.SourceStabilityStatement
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction

/-! # Positivity of stable unit orbital integrals in MW X.7.7 -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.UnitMass

open GroupScheme HarmonicAnalysis Endoscopy Endoscopy.SimultaneousTransfer Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (A : SourceSpace F)

/-- The unit test in the rational twisted chart, also allowing other compact
open subsets in place of the hyperspecial coset. -/
def test (K : Set (rationalPoints A.G)) (ho : IsClopen K) (hc : IsCompact K) :
    SchwartzBruhat (rationalPoints A.G) :=
  ⟨K.indicator 1, (LocallyConstant.charFn ℂ ho).isLocallyConstant,
    HasCompactSupport.of_support_subset_isCompact hc Set.support_indicator_subset⟩

/-- Quotient volume of the part of one rational orbit in the support,
with the square-root discriminant. -/
def mass (K : Set (rationalPoints A.G)) (p : Regular A.α) : ℝ :=
  (sqrtDiscriminant A.α p.val).re *
    (A.D.neutral p).ν.real ((cosetOrbit (rationalTwist A.α) p.val (A.D.le p)) ⁻¹' K)

def stableMass (R : StableSource A) (K : Set (rationalPoints A.G)) (p : Regular A.α) : ℝ :=
  ∑ r ∈ (R.classes p).reps, mass A K r

/-- The stable integral is a nonnegative real number. It is positive precisely
when the stable class meets the compact open set. -/
def Statement : Prop :=
  SourceStabilityLaws.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : SourceSpace F) (R : StableSource A)
    (K : Set (rationalPoints A.G)) (ho : IsClopen K) (hc : IsCompact K) (p : Regular A.α),
    A.D.normalized A.d p (test A K ho hc) = (mass A K p : ℂ) ∧
    0 ≤ mass A K p ∧
    (0 < mass A K p ↔ ∃ g, (rationalTwist A.α).conj g p.val ∈ K) ∧
    stableRow A.tests (sourceRows A R) p (A.tests.classOf (test A K ho hc)) =
      (stableMass A R K p : ℂ) ∧
    0 ≤ stableMass A R K p ∧
    (0 < stableMass A R K p ↔ ∃ y ∈ K, geometricConjugate A.α p.val y) ∧
    (p.val ∈ K → 0 < stableMass A R K p)

end Langlands.Stabilization.Local.UnitMass
