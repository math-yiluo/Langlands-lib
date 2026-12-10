import Langlands.Representation.RealReductive.InducedCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Normalized induced representations of nonzero representations in split rank at most one

`NormalizedInductionNontrivialRankOneStatement R` is `NormalizedInductionNontrivialStatement R`
(module `InducedCartanCharacterReductionStatement`) under the one extra hypothesis
`R.HasSplitRankAtMostOne`: every θ-stable Cartan subalgebra of `R` has split rank at most one
modulo the Lie algebra of the split component `A_G` (`RealReductiveGroup.splitRank`).

The conclusion is that of `NormalizedInductionNontrivialStatement`: for a parabolic pair `P`,
a Hilbert representation `σ` of `M = P.zeroLeviSubgroup` on a nonzero space and `ν ∈ 𝔞_ℂ^*`,
the space of the normalized induced representation `P.normalizedInduction σ ν` (Knapp 1986,
Ch. VII, §1, (7.2), printed p. 168) is nonzero.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Induced representations of nonzero representations are nonzero, split rank at most one.**
The restriction of `NormalizedInductionNontrivialStatement` to the groups `R` with
`R.HasSplitRankAtMostOne`: if every θ-stable Cartan subalgebra of `R` has split rank at most one
modulo `𝔞_G`, then the conclusion of `NormalizedInductionNontrivialStatement R` holds, for
representations `σ` of `M` in the universe `w`. -/
def NormalizedInductionNontrivialRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → NormalizedInductionNontrivialStatement.{u, v, w} R

end Langlands.RealReductive
