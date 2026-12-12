import Langlands.Representation.RealReductive.InducedCartanCharacterStatement
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionProof
import Langlands.Representation.RealReductive.NormalizedInductionNontrivialProof
import Langlands.Representation.RealReductive.InducedCharacterDistributionProof
import Langlands.Representation.RealReductive.LeviClassRepresentativesProof
import Langlands.Representation.RealReductive.InducingCharacterTermInvarianceProof

/-!
# Characters of induced representations on Cartan subgroups: proof

This module proves `InducedCartanCharacterStatement R` for every real reductive group `R`
(`inducedCartanCharacter`), item S14.6 of the real reductive groups design. The reduction
`inducedCartanCharacterReduction` is applied to its four parts:

* `normalizedInductionNontrivial R` (normalized induction of a nonzero representation is
  nonzero);
* `inducedCharacterDistribution R` (the induced character formula in distribution form);
* `leviClassRepresentatives R` (finitely many `MA`-classes in a regular `⁰G`-class);
* `inducingCharacterTermInvariance R` (the inducing character term is invariant under
  conjugation by `MA`).
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Characters of induced representations on Cartan subgroups** (Knapp 1986, §X.3,
(10.20)–(10.23), printed pp. 347–349). For `R` with connected real points, a parabolic pair `P`
and basic data `(δ, ν)`, a regular character function `Θ` of `π_{δ,ν}` vanishes at almost every
regular point of `⁰G` not conjugate into `MA`, and on every θ-stable Cartan subgroup lying in
`MA` it is given at almost every regular point by the induced character formula
(conclusions (a) and (b) of `InducedCartanCharacterStatement`). The proof applies
`inducedCartanCharacterReduction` to the four parts. -/
theorem inducedCartanCharacter (R : RealReductiveGroup 𝔸 G) :
    InducedCartanCharacterStatement.{u, v, w} R :=
  inducedCartanCharacterReduction R (normalizedInductionNontrivial R)
    (inducedCharacterDistribution R) (leviClassRepresentatives R)
    (inducingCharacterTermInvariance R)

end Langlands.RealReductive
