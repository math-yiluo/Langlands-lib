# Characters of induced representations on Cartan subgroups: proof

The module `InducedCartanCharacterProof` proves

`theorem Langlands.RealReductive.inducedCartanCharacter (R : RealReductiveGroup 𝔸 G) :
InducedCartanCharacterStatement R`

for every real reductive group `R`, at the universe parameters `u`, `v`, `w` of the statement.
`InducedCartanCharacterStatement` is item S14.6 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md):
for `R` with connected real points, a parabolic pair `P = MAN` and basic data `(δ, ν)`, a regular
character function `Θ` of the induced representation `π_{δ,ν}` (a) vanishes at almost every
regular point of `⁰G` that is not conjugate into `MA`, and (b) on every θ-stable Cartan subgroup
`H' ⊆ MA` satisfies, at almost every regular `h ∈ H'`,
`|D_G(h)|^{1/2} Θ(h) = Σ_{x ∈ s} |D_{MA}(x)|^{1/2} (Θ_δ ⊗ e^ν)(x)` for every finite set `s` of
representatives of the `MA`-classes in the `⁰G`-class of `h`, and such a set exists (Knapp 1986,
§X.3, (10.20)–(10.23), printed pp. 347–349). The page of `InducedCartanCharacterStatement`
states the hypotheses and conclusions in full.

## Proof

The module `InducedCartanCharacterReductionProof` proves, for every `R`, that
`InducedCartanCharacterStatement R` follows from four statements
(`inducedCartanCharacterReduction`). The proof supplies them:

1. `normalizedInductionNontrivial R` (module `NormalizedInductionNontrivialProof`): the
   normalized induced representation of a nonzero representation of `M` is nonzero;
2. `inducedCharacterDistribution R` (module `InducedCharacterDistributionProof`): the induced
   character formula in distribution form, `Θ_{π_{δ,ν}}(f) = ∫_{⁰G} f Θ_ind dμ`;
3. `leviClassRepresentatives R` (module `LeviClassRepresentativesProof`): the `MA`-classes in
   a regular `⁰G`-conjugacy class have a finite set of representatives;
4. `inducingCharacterTermInvariance R` (module `InducingCharacterTermInvarianceProof`): the
   inducing character term is invariant under conjugation by `MA`.

The proof is the term

`inducedCartanCharacterReduction R (normalizedInductionNontrivial R)
(inducedCharacterDistribution R) (leviClassRepresentatives R)
(inducingCharacterTermInvariance R)`.

The mathematics of each step is on the page of the module that proves it. The page of
`InducedCartanCharacterReductionProof` explains how the four statements give (a) and (b).

## Source

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples* (1986),
§X.3, (10.20)–(10.27), printed pp. 347–353, as recorded on the page of
`InducedCartanCharacterStatement`. The proof follows the decomposition of the module
`InducedCartanCharacterReductionStatement` and not a particular argument in that source.
