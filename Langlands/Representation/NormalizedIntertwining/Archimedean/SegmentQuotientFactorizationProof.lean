import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientFactorizationReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedCocycleReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedCocycleProof

/-!
# The archimedean segment square

Mœglin–Waldspurger (1989), §I.11 (i), p. 641, for `F = ℝ` and `F = ℂ`: the square through the
normalized segment image commutes. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The factorization square through the normalized segment image holds over `ℝ` and `ℂ`. -/
theorem segmentQuotientFactorization : SegmentQuotientFactorizationStatement :=
  segmentQuotientFactorizationStatement_of_restrictedCocycleStatement
    (restrictedCocycle_of_normalizedCocycle normalizedCocycle)

end Langlands.NormalizedIntertwining.Archimedean
