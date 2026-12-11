import Langlands.Representation.RealReductive.InducedCartanCharacterRankOneStatement
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionProof
import Langlands.Representation.RealReductive.NormalizedInductionNontrivialProof
import Langlands.Representation.RealReductive.InducedCharacterDistributionRankOneProof
import Langlands.Representation.RealReductive.LeviClassRepresentativesProof
import Langlands.Representation.RealReductive.InducingCharacterTermInvarianceProof

/-!
# Characters of induced representations on Cartan subgroups in split rank at most one: proof

This module proves `InducedCartanCharacterRankOneStatement R` for every real reductive group `R`
(`inducedCartanCharacterRankOne`). Under `R.HasSplitRankAtMostOne`, the reduction
`inducedCartanCharacterReduction` is applied to its four parts:

* `normalizedInductionNontrivial R` (normalized induction of a nonzero representation is
  nonzero);
* `inducedCharacterDistributionRankOne R`, applied to the hypothesis
  `R.HasSplitRankAtMostOne` (the induced character formula in distribution form);
* `leviClassRepresentatives R` (finitely many `MA`-classes in a regular `⁰G`-class);
* `inducingCharacterTermInvariance R` (the inducing character term is invariant under
  conjugation by `MA`).

Only the second part uses the split rank hypothesis.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Characters of induced representations on Cartan subgroups, split rank at most one.**
If every θ-stable Cartan subalgebra of `R` has split rank at most one modulo `𝔞_G`, the
conclusions of `InducedCartanCharacterStatement R` hold. The proof applies
`inducedCartanCharacterReduction` to the four parts, the induced character formula in
distribution form being `inducedCharacterDistributionRankOne`. -/
theorem inducedCartanCharacterRankOne (R : RealReductiveGroup 𝔸 G) :
    InducedCartanCharacterRankOneStatement.{u, v, w} R := fun hRank =>
  inducedCartanCharacterReduction R (normalizedInductionNontrivial R)
    (inducedCharacterDistributionRankOne R hRank) (leviClassRepresentatives R)
    (inducingCharacterTermInvariance R)

end Langlands.RealReductive
