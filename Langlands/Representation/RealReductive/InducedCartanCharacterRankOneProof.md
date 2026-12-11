# Characters of induced representations on Cartan subgroups in split rank at most one: proof

The module `InducedCartanCharacterRankOneProof` proves

`theorem Langlands.RealReductive.inducedCartanCharacterRankOne (R : RealReductiveGroup 𝔸 G) :
InducedCartanCharacterRankOneStatement R`

for every real reductive group `R`, at the universe parameters `u`, `v`, `w` of the statement.
`InducedCartanCharacterRankOneStatement R` is the implication
`R.HasSplitRankAtMostOne → InducedCartanCharacterStatement R`: if every θ-stable Cartan
subalgebra of `R` has split rank at most one modulo the Lie algebra `𝔞_G` of the split
component, then the characters of the induced representations `π_{δ,ν}` of basic data are given
on the θ-stable Cartan subgroups by the induced character formula (Knapp 1986, §X.3,
(10.20)–(10.27), printed pp. 347–353). The page of `InducedCartanCharacterStatement` states the
hypotheses and the conclusions (a) and (b).

## Proof

The module `InducedCartanCharacterReductionProof` proves, for every `R`, that
`InducedCartanCharacterStatement R` follows from four statements
(`inducedCartanCharacterReduction`). Given `R.HasSplitRankAtMostOne`, the proof supplies them:

1. `normalizedInductionNontrivial R` (module `NormalizedInductionNontrivialProof`): the
   normalized induced representation of a nonzero representation of `M` is nonzero;
2. `inducedCharacterDistributionRankOne R hRank` (module
   `InducedCharacterDistributionRankOneProof`), where `hRank : R.HasSplitRankAtMostOne`: the
   induced character formula in distribution form, `Θ_{π_{δ,ν}}(f) = ∫_{⁰G} f Θ_ind dμ`;
3. `leviClassRepresentatives R` (module `LeviClassRepresentativesProof`): the `MA`-classes in
   a regular `⁰G`-conjugacy class have a finite set of representatives;
4. `inducingCharacterTermInvariance R` (module `InducingCharacterTermInvarianceProof`): the
   inducing character term is invariant under conjugation by `MA`.

The first, third and fourth statements hold for every `R`. Only the second is used in its split
rank at most one form, the implication `InducedCharacterDistributionRankOneStatement R`, which
is applied to `hRank`. The proof is the term

`fun hRank => inducedCartanCharacterReduction R (normalizedInductionNontrivial R)
(inducedCharacterDistributionRankOne R hRank) (leviClassRepresentatives R)
(inducingCharacterTermInvariance R)`.

The mathematics of each step is on the page of the module that proves it. The page of
`InducedCartanCharacterReductionProof` explains how the four statements give the conclusions.

## Source

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples* (1986),
§X.3, (10.20)–(10.27), printed pp. 347–353, as recorded on the page of
`InducedCartanCharacterStatement`. The proof follows the decomposition of the module
`InducedCartanCharacterReductionStatement` and not a particular argument in that source.
