import Langlands.AlgebraicGeometry.NormalCrossingsCompactificationReduction
import Langlands.AlgebraicGeometry.PrincipalizationProof
import Langlands.AlgebraicGeometry.ResolutionOfSingularitiesProof

/-! # Smooth normal crossings compactifications of smooth affine complex schemes

`smoothAffineNormalCrossingsCompactification` proves
`SmoothAffineNormalCrossingsCompactificationStatement`: every smooth affine scheme over `ℂ`
is an open subscheme of a smooth proper scheme over `ℂ` whose complement is a strict normal
crossings divisor. It applies `normalCrossingsCompactificationReduction` to
`resolutionOfSingularities` and `principalization`. -/

namespace Langlands.AlgebraicGeometry

/-- Every smooth affine scheme over `ℂ` has an open immersion over `ℂ` into a smooth proper
scheme over `ℂ` whose complement is a strict normal crossings divisor (SGA 1, Exposé XII,
proof of Théorème 5.1, step c), from Hironaka's resolution of singularities and
principalization in the form of Kollár's Theorems 36 and 35). -/
theorem smoothAffineNormalCrossingsCompactification :
    SmoothAffineNormalCrossingsCompactificationStatement :=
  normalCrossingsCompactificationReduction resolutionOfSingularities principalization

end Langlands.AlgebraicGeometry
