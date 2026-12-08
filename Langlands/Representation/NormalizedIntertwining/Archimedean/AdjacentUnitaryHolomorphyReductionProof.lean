import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryRankOne
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence

/-!
# Proof of the reduction of adjacent holomorphy on the unitary axis

The statement `AdjacentUnitaryHolomorphyReductionStatement` follows from the rank-one theorem
`adjacentUnitaryHolomorphy_of` for the archimedean parameter systems of `ℝ` and `ℂ`. See the
paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean

theorem adjacentUnitaryHolomorphyReduction : AdjacentUnitaryHolomorphyReductionStatement := by
  intro hadj hcoc hunn
  refine ⟨?_, ?_⟩
  · exact adjacentUnitaryHolomorphy_of hadj.1 hcoc.1
      (fun a _ _ _ hπ σ => exists_realNormalizedPresentation hunn.1 a hπ σ)
      realPairEpsilon_differentiable
      (fun _ σ ds => exists_normalizingNumerator_ne_zero
        (fun xs ys z h => realPairLFactorRightHalfPlaneRegularity xs ys z h) σ ds)
      (fun _ hb => hb)
  · exact adjacentUnitaryHolomorphy_of hadj.2 hcoc.2
      (fun a _ _ _ hπ σ => exists_complexNormalizedPresentation hunn.2 a hπ σ)
      complexPairEpsilon_differentiable
      (fun _ σ ds => exists_normalizingNumerator_ne_zero
        (fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h) σ ds)
      (fun _ hb => hb)

end Langlands.NormalizedIntertwining.Archimedean
