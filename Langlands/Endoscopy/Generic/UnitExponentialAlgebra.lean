import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialConjugacy
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-! # Recovering a Lie parameter from an invertible exponential -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace

universe f a

/-- A nonzero scalar multiple of a Lie parameter with invertible exponential
has the same generated algebra and separability as every positive power
of that exponential. The exponential takes natural multiples to powers. -/
def UnitExponentialAlgebraStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F] [ProperSpace F]
    {A : Type a} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
    [NonarchimedeanAddGroup A] (x : A) (c : Fˣ) (n : ℕ),
    IsUnit (exp (c • x)) → n ≠ 0 →
    (∀ k : ℕ, exp (k • (c • x)) = exp (c • x) ^ k) ∧
    Algebra.adjoin F {exp (c • x) ^ n} = Algebra.adjoin F {x} ∧
    (IsSeparable F (exp (c • x) ^ n) ↔ IsSeparable F x)

end Langlands.Endoscopy.Generic
