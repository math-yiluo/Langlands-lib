import Langlands.Representation.RealReductive.InducedCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Invariance of the inducing character term in split rank at most one

`InducingCharacterTermInvarianceRankOneStatement R` is `InducingCharacterTermInvarianceStatement R`
(module `InducedCartanCharacterReductionStatement`) under the one extra hypothesis
`R.HasSplitRankAtMostOne`: every θ-stable Cartan subalgebra of `R` has split rank at most one
modulo the Lie algebra of the split component `A_G` (`RealReductiveGroup.splitRank`).

The conclusion is that of `InducingCharacterTermInvarianceStatement`: for every parabolic pair
`P` of `R`, the term `|D_{MA}(z)|^{1/2} Θ_δ(m) e^{ν(H)}` (`z = m exp H`) of
`ParabolicPair.inducingCharacterTerm` is invariant under conjugation by `MA = P.leviSubgroup`.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The inducing character term is a class function on `MA`, split rank at most one.** The
restriction of `InducingCharacterTermInvarianceStatement` to the groups `R` with
`R.HasSplitRankAtMostOne`: if every θ-stable Cartan subalgebra of `R` has split rank at most one
modulo `𝔞_G`, then the conclusion of `InducingCharacterTermInvarianceStatement R` holds, for
representations `δ` of `M` in the universe `w`. -/
def InducingCharacterTermInvarianceRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → InducingCharacterTermInvarianceStatement.{u, v, w} R

end Langlands.RealReductive
