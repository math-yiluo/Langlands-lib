import Langlands.Representation.RealReductive.InducedCartanCharacterStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Characters of induced representations on Cartan subgroups in split rank at most one

`InducedCartanCharacterRankOneStatement R` is `InducedCartanCharacterStatement R` under the one
extra hypothesis `R.HasSplitRankAtMostOne`: every θ-stable Cartan subalgebra of `R` has split
rank at most one modulo the Lie algebra of the split component `A_G`
(`RealReductiveGroup.splitRank`).

The conclusions are those of `InducedCartanCharacterStatement` (Knapp 1986, §X.3,
(10.20)–(10.27), printed pp. 347–353), for every parabolic pair `P` of `R` and all basic data
`(δ, ν)`; the paired Markdown page describes the parabolic pairs that occur.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Characters of induced representations on Cartan subgroups, split rank at most one.**
The restriction of `InducedCartanCharacterStatement` to the groups `R` with
`R.HasSplitRankAtMostOne`: if every θ-stable Cartan subalgebra of `R` has split rank at most one
modulo `𝔞_G`, then the conclusions of `InducedCartanCharacterStatement R` hold, for
representations `δ` of `M` in the universe `w`. -/
def InducedCartanCharacterRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → InducedCartanCharacterStatement.{u, v, w} R

end Langlands.RealReductive
