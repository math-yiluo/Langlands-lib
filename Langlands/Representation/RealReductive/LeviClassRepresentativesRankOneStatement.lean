import Langlands.Representation.RealReductive.InducedCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Finitely many Levi classes in a regular conjugacy class, split rank at most one

`LeviClassRepresentativesRankOneStatement R` is `LeviClassRepresentativesStatement R` under the
one extra hypothesis `R.HasSplitRankAtMostOne`: every θ-stable Cartan subalgebra of `R` has
split rank at most one modulo the Lie algebra of the split component `A_G`
(`RealReductiveGroup.splitRank`).

The conclusion is that of `LeviClassRepresentativesStatement` (module
`InducedCartanCharacterReductionStatement`): for every parabolic pair `P` and every regular
`g ∈ ⁰G`, the `MA`-conjugacy classes of the elements of `MA` that are `⁰G`-conjugate to `g` have
a finite set of representatives.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Finitely many Levi classes in a regular conjugacy class, split rank at most one.**
The restriction of `LeviClassRepresentativesStatement` to the groups `R` with
`R.HasSplitRankAtMostOne`: if every θ-stable Cartan subalgebra of `R` has split rank at most one
modulo `𝔞_G`, then the conclusion of `LeviClassRepresentativesStatement R` holds. -/
def LeviClassRepresentativesRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → LeviClassRepresentativesStatement.{u, v} R

end Langlands.RealReductive
