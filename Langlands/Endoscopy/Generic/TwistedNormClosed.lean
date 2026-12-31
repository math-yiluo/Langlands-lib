import Langlands.HarmonicAnalysis.UnitConjugation.SeparableOrbitalPoint
import Langlands.TraceFormula.TwistedOrbitHomeomorph
import Mathlib.Analysis.Normed.Algebra.Basic

/-! # Rational twisted orbits with separable norm -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Polynomial TraceFormula Filter
open scoped _root_.Topology
universe a f

/-- A separable annihilator of the norm makes the rational twisted orbit
closed and locally exhaustive on the locus of this annihilator. -/
def TwistedNormClosedStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    {A : Type a} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
    (θ : Aˣ ≃ₜ* Aˣ), Function.Involutive θ →
    ∀ (p : F[X]), p.Separable → ∀ x : Aˣ, aeval (x * θ x).val p = 0 →
      IsClosed (TwistedOrbit θ x) ∧
      ∀ᶠ y in 𝓝 x, aeval (y * θ y).val p = 0 → y ∈ TwistedOrbit θ x

end Langlands.Endoscopy.Generic
