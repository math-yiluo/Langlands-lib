import Langlands.Representation.RealReductive.CartanRootSpaceFinrankProof
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterNumeratorRankOneStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionProof
import Langlands.Representation.RealReductive.EllipticCartanSubgroupExpProof
import Langlands.Representation.RealReductive.EllipticCartanWeylSignProof

/-!
# Part (a′) of `DiscreteSeriesCartanCharacterStatement` in split rank at most one

This file proves `DiscreteSeriesCartanParameterNumeratorRankOneStatement R` for every `R`:
Harish-Chandra's character formula on a compact Cartan subgroup for the discrete series of a
regular parameter, written on the ρ-cover, for the groups of split rank at most one.

The reduction `discreteSeriesCartanParameterNumeratorReduction R` derives part (a′) for `R` from
three statements about `R`, each proved in the Library for every `R`:

* `EllipticCartanSubgroupExpStatement R` by `ellipticCartanSubgroupExp R`;
* `EllipticCartanWeylSignStatement R` by `ellipticCartanWeylSign R`;
* `CartanRootSpaceFinrankStatement R` by `RealReductiveGroup.finrank_cartanRootSpace_eq_one`.

The hypothesis `R.HasSplitRankAtMostOne` is not used.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Part (a′) of `DiscreteSeriesCartanCharacterStatement` in split rank at most one**
(Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986, Theorem 12.7, printed p. 436).
-/
theorem discreteSeriesCartanParameterNumeratorRankOne (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesCartanParameterNumeratorRankOneStatement.{u, v, w} R := fun _ =>
  discreteSeriesCartanParameterNumeratorReduction R (ellipticCartanSubgroupExp R)
    (ellipticCartanWeylSign R) (cartanRootSpaceFinrank R)

end Langlands.RealReductive
