import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementHolomorphyReduction

/-!
# Archimedean holomorphy and nonvanishing through block refinement: the proof

Proves `RefinementHolomorphyStatement`, the refinement step in the proof of
Mœglin–Waldspurger 1989, Proposition I.10, over `ℝ` and `ℂ`, by applying the reduction
`refinementHolomorphy_of_refinedIntertwiningAtPoint` to the theorem
`refinedIntertwiningAtPoint : RefinedIntertwiningAtPointStatement`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The refinement step in the proof of Mœglin–Waldspurger 1989, Proposition I.10, for
`GL_N(ℝ)` and `GL_N(ℂ)`: if the normalized operators of the refined family of blocks are
holomorphic and nonzero at the refined point for every permutation, then those of the coarse
family are holomorphic and nonzero at the coarse point for every permutation of the blocks. -/
theorem refinementHolomorphy : RefinementHolomorphyStatement :=
  refinementHolomorphy_of_refinedIntertwiningAtPoint refinedIntertwiningAtPoint

end Langlands.NormalizedIntertwining.Archimedean
