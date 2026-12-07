import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# Denominators of archimedean normalized intertwining presentations

A common denominator for the compact picture is sought as a product of entire
one-variable factors in the inversion differences of the block permutation.
The same denominator is used for every compact-finite vector.
-/

open Langlands.GeneralLinear
open scoped BigOperators

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Every archimedean normalized intertwining operator for irreducible admissible
blocks has a meromorphic presentation whose denominator is a product of nonzero
entire functions of the individual inversion differences. -/
def InversionDenominatorFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ σ : Equiv.Perm (Fin B.length),
      ∃ (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
        (d : Fin B.length × Fin B.length → ℂ → ℂ),
        IsNormalizedPresentation S a σ π P ∧
        (∀ ij ∈ permutationInversions B.length σ, Differentiable ℂ (d ij) ∧ d ij ≠ 0) ∧
        ∀ z, P.den z = ∏ ij ∈ permutationInversions B.length σ, d ij (z ij.1 - z ij.2)

/-- The inversion denominator statement for real and complex general linear groups. -/
def InversionDenominatorStatement : Prop :=
  InversionDenominatorFor ℝ realParameterSystem ∧
    InversionDenominatorFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
