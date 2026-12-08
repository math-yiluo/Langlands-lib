# Reduction of the multiplier-one character formula to regularity and the compact Cartan formula

The file states
`Langlands.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacterReductionStatement`
and does not prove it. For a Harris similitude datum `D` and signature charts `C` it is the
implication

`HarrisMultiplierOneRegularCharacterStatement D C →
HarrisMultiplierOneCompactCartanCharacterStatement D C →
HarrisMultiplierOneDiscreteSeriesCharacterStatement D C`,

with the same universes `u, v, w, h` throughout.

## The three statements

- `HarrisMultiplierOneRegularCharacterStatement` is Harish-Chandra's regularity theorem on
  the multiplier-one subgroup `H = ker ν`: the action `harrisSummandAction` of `H` on the
  closure of an irreducible `(𝔤, K)`-submodule of a representation unitary on `G₁` has a
  regular character function (`IsMultiplierOneRegularCharacter`). Source: Knapp,
  *Representation theory of semisimple groups* (1986), Theorem 10.36, p. 372.
- `HarrisMultiplierOneCompactCartanCharacterStatement` is Harish-Chandra's character
  formula on the compact Cartan subgroup for the irreducible summands of a discrete series,
  in his normalization: a regular parameter `λ` with `λ - ρ` integral and the right
  infinitesimal character, and the value
  `(-1)^(n-1) Σ_{w ∈ W_K} det(w) ξ_{wλ - δ} / ∏_{α > 0} (1 - ξ_{-α})` of every regular
  character function at the regular diagonal elements, over the roots positive on `λ`.
  Source: Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116
  (1966), §41, Theorem 16, p. 96; Knapp (1986), Theorem 12.7, p. 436.
- `HarrisMultiplierOneDiscreteSeriesCharacterStatement` asks for a regular character
  function together with the same formula written with a strictly decreasing integral
  weight `ℓ`, a permutation `e` and the Weyl denominator `harrisWeylDenominator`.

## Why it holds

The first premise gives the function `Ψ`; the second gives `λ` and the values of `Ψ` at the
regular diagonal elements. The conclusion follows by a change of normalization: sorting the
integral weight `b = λ + (n - 1)/2` decreasingly gives `ℓ` and `e`, the half-sum of the roots
positive on `λ` is `(n - 1)/2 - e` in each block, and `∏_{α > 0} (1 - ξ_{-α})` times the
character with exponents `n - 1 - e` is the Weyl denominator of the reordered entries,
`sgn(e)` times `harrisWeylDenominator`. The page of
`HarrisMultiplierOneDiscreteSeriesCharacterStatement` describes the same translation
(its items *Integral shift*, *Chamber* and *Sign*).

## Provenance

The statement is derived: it separates the two analytic inputs of Harish-Chandra's
formula on `H`, the regularity of the character and its values on the compact Cartan
subgroup, from the elementary translation between Harish-Chandra's normalization and the
one of `HarrisMultiplierOneDiscreteSeriesCharacterStatement`.
