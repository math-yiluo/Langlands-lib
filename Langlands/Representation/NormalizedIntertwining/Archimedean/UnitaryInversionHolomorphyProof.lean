import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphyReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedCocycleProof

/-!
# Holomorphy of archimedean normalized operators at unitary inversion differences

The theorem `unitaryInversionHolomorphy` proves `UnitaryInversionHolomorphyStatement`, the first
assertion of Mœglin–Waldspurger (1989), §I.1 (3), for `GL_N(ℝ)` and `GL_N(ℂ)`.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Mœglin–Waldspurger (1989), §I.1 (3), first assertion, over `ℝ` and `ℂ`: for unitarizable
irreducible admissible blocks and `Re(s_i - s_j) = 0` on the inversions of `σ`, the normalized
operator `N(σ, π, ·)` is holomorphic at `s`. -/
theorem unitaryInversionHolomorphy : UnitaryInversionHolomorphyStatement :=
  unitaryInversionHolomorphyReduction normalizedCocycle unnormalizedPresentationExistence
    (adjacentUnitaryHolomorphyReduction adjoint normalizedCocycle
      unnormalizedPresentationExistence)

end Langlands.NormalizedIntertwining.Archimedean
