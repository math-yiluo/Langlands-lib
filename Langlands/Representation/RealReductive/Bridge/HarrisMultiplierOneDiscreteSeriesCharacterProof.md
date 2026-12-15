# Harish-Chandra's discrete-series character formula on the multiplier-one Harris group

The module proves `harrisMultiplierOneDiscreteSeriesCharacter_holds :
HarrisMultiplierOneDiscreteSeriesCharacterStatement D C` for every Harris similitude datum `D`
and signature charts `C`, at all universe parameters `{u, v, w, h}`. The statement is
Harish-Chandra's character formula for the discrete series (Harish-Chandra, *Discrete series
for semisimple Lie groups II*, Acta Math. 116 (1966), §41, Theorem 16, p. 96, and Knapp,
*Representation theory of semisimple groups*, 1986, Theorem 12.7, p. 436) on the multiplier-one
group `H = ker ν = ∏_τ U(p_τ, q_τ)`, written in the normalization of the statement's Markdown.

## Proof

The proof is a single application of the implication
`harrisMultiplierOneDiscreteSeriesCharacterReduction D C :
HarrisMultiplierOneRegularCharacterStatement D C →
HarrisMultiplierOneCompactCartanCharacterStatement D C →
HarrisMultiplierOneDiscreteSeriesCharacterStatement D C`
(module `Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacterReduction`)
to the following two results.

- `harrisMultiplierOneRegularCharacter D C : HarrisMultiplierOneRegularCharacterStatement D C`
  (module `Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneRegularCharacter`),
  Harish-Chandra's regularity theorem on `H` (Knapp 1986, Theorem 10.2, pp. 333–334, and
  Theorem 10.36, p. 372). It supplies a regular character function `Ψ` for the action
  `harrisSummandAction` of `H` on the closure of the irreducible summand.
- `harrisMultiplierOneCompactCartanCharacter D C :
  HarrisMultiplierOneCompactCartanCharacterStatement D C`
  (module `Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacter`),
  Harish-Chandra's formula on the compact Cartan subgroup in his normalization (roots positive
  on the parameter `λ`, half-sum `δ`, torus characters `ξ_{wλ - δ}`).

The reduction sorts the shifted parameter into a strictly decreasing integral weight `ℓ`
in each block. The sorting permutation `e` determines the sign that appears when the
positive-root product is rewritten using the Vandermonde denominator. This gives the
required formula for `Ψ` at regular diagonal elements.
