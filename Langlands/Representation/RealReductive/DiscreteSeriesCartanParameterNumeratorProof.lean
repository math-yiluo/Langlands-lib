import Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterNumeratorRankOneProof

/-!
# Part (a′) of `DiscreteSeriesCartanCharacterStatement`

This file proves `DiscreteSeriesCartanParameterNumeratorStatement R` for every `R`:
Harish-Chandra's character formula on a compact Cartan subgroup for the discrete series of a
regular parameter, written as a signed alternating sum on the ρ-cover.

The reduction `discreteSeriesCartanParameterNumeratorReduction R` derives the formula for `R`
from `EllipticCartanSubgroupExpStatement R`, `EllipticCartanWeylSignStatement R` and
`CartanRootSpaceFinrankStatement R`, which `ellipticCartanSubgroupExp R`,
`ellipticCartanWeylSign R` and `cartanRootSpaceFinrank R` prove for every `R`, whatever its split
rank.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Part (a′) of `DiscreteSeriesCartanCharacterStatement`**: Harish-Chandra's character formula
on a compact Cartan subgroup for the discrete series of a regular parameter, on the ρ-cover
(Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986, Theorem 12.7, printed p. 436).
-/
theorem discreteSeriesCartanParameterNumerator (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesCartanParameterNumeratorStatement.{u, v, w} R :=
  discreteSeriesCartanParameterNumeratorReduction R (ellipticCartanSubgroupExp R)
    (ellipticCartanWeylSign R) (cartanRootSpaceFinrank R)

end Langlands.RealReductive
