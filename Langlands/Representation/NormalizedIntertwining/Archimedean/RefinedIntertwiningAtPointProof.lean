import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.ProductParameterProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedPullbackProof

/-!
# Archimedean normalized operators and induction in stages at a point: the proof

Proves `RefinedIntertwiningAtPointStatement` (Mœglin–Waldspurger 1989, §I.11, p. 641, and
§I.2 (5), p. 609) by applying the reduction `refinedIntertwiningAtPoint_of` to the theorems
`productParameter : ProductParameterStatement` and
`refinedPullbackStatement_proof : RefinedPullbackStatement`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Mœglin–Waldspurger 1989, §I.11 and §I.2 (5): over `ℝ` and `ℂ`, the normalized intertwining
operator of a family of blocks at a regular point agrees with the normalized operator of the
refined family at the refined point, transported along induction in stages. -/
theorem refinedIntertwiningAtPoint : RefinedIntertwiningAtPointStatement :=
  refinedIntertwiningAtPoint_of productParameter refinedPullbackStatement_proof

end Langlands.NormalizedIntertwining.Archimedean
