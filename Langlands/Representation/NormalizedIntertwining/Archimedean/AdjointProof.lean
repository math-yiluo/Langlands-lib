import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryPairFactorConjugationProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedAdjointProof

/-!
# Adjoint of the archimedean normalized intertwining operators

Mœglin–Waldspurger (1989), §I.1 (4), for `F = ℝ` and `F = ℂ`: the adjoint of `N(σ, π, s)` for
the Hermitian pairing of the compact pictures is `N(σ⁻¹, σπ, -σs̄)`. The proof applies
`adjointReduction` to `unnormalizedAdjoint`, the adjoint property of the unnormalized integrals,
and to `unitaryPairFactorConjugation`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Mœglin–Waldspurger (1989), §I.1 (4), for `F = ℝ` and `F = ℂ`: the adjoint property of the
archimedean normalized intertwining operators. -/
theorem adjoint : AdjointStatement :=
  adjointReduction unnormalizedAdjoint unitaryPairFactorConjugation

end Langlands.NormalizedIntertwining.Archimedean
