import Langlands.Representation.RealReductive.TwistedOrbitProperStatement

/-! # Continuity of normalized twisted orbital integrals on compact regular parameters -/

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula MeasureTheory

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

set_option autoImplicit false

/-- Over a compact set of regular parameters in the unitary subgroup, the integral of a
test function along twisted conjugation against the whole-group Haar measure is continuous.
It equals the quotient orbital integral multiplied by the centralizer mass. -/
def ComplexTwistedOrbitalContinuityStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
  ∀ (μ : Measure (ComplexGroup n)), μ.IsHaarMeasure →
  ∀ (f : ComplexGroup n → ℂ), Continuous f → HasCompactSupport f →
  ∀ C : Set (ComplexGroup n), IsCompact C →
    C ⊆ ((compactInvolution n).unitary : Set (ComplexGroup n)) →
    (∀ t ∈ C, ClozelRealPlace.IsRegular (σ.twistedNorm t)) →
    ContinuousOn (fun t => ∫ x, f (twistedConj σ.inverseUnits x t) ∂μ) C ∧
    ∀ t ∈ C, ∀ (c : ℝ) (O : ClozelRealPlace.OrbitMeasures μ
      (twistedCentralizer σ.inverseUnits t) (fun g => (g : MatrixAlgebra n))
      (twistedCentralizerLie σ t) c),
      ((O.centralizer Set.univ).toReal : ℂ) * twistedOrbitalIntegral σ.inverseUnits t O.quotient f =
        ∫ x, f (twistedConj σ.inverseUnits x t) ∂μ

end Langlands.RealReductive
