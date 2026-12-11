# Proof of `DiscreteSeriesCartanParameterNumeratorRankOneStatement`

Module: `Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterNumeratorRankOneProof`.

## Statements proved

- `cartanRootSpaceFinrank R : CartanRootSpaceFinrankStatement R`: for every θ-stable Cartan
  subalgebra `𝔥` of `𝔤` and every root `α` of `(𝔤_ℂ, 𝔥_ℂ)`, the root space `(𝔤_ℂ)_α` is
  one-dimensional over `ℂ`. The statement `CartanRootSpaceFinrankStatement` is defined in
  `Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionStatement`.
- `discreteSeriesCartanParameterNumeratorRankOne R :
  DiscreteSeriesCartanParameterNumeratorRankOneStatement.{u, v, w} R`, for every
  `R : RealReductiveGroup 𝔸 G`: if every θ-stable Cartan subalgebra of `R` has split rank at most
  one (`R.HasSplitRankAtMostOne`), then part (a′) of `DiscreteSeriesCartanCharacterStatement`,
  `DiscreteSeriesCartanParameterNumeratorStatement R`, holds. This is Harish-Chandra's character
  formula on a compact Cartan subgroup for the discrete series of a regular parameter
  (Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986, Theorem 12.7, printed
  p. 436). It is written as the signed alternating sum
  `Δ Θ = (−1)^q ε_I(P₀, P) Σ_w ε_I(w) (w · η)` on the regular points of the ρ-cover of the
  Cartan subgroup `B` (`HasSignedCartanNumerator`).

## The proof

`cartanRootSpaceFinrank` is `RealReductiveGroup.finrank_cartanRootSpace_eq_one`
(module `Langlands.Representation.RealReductive.CartanRootMultiplicity`), applied to each
θ-stable Cartan subalgebra and each root.

`discreteSeriesCartanParameterNumeratorRankOne` applies the theorem
`discreteSeriesCartanParameterNumeratorReduction R`
(module `Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionProof`).
That theorem derives `DiscreteSeriesCartanParameterNumeratorStatement R` from three hypotheses
about `R`. Each hypothesis is supplied by a theorem that holds for every `R`:

| Hypothesis | Theorem | Module |
| --- | --- | --- |
| `EllipticCartanSubgroupExpStatement R` | `ellipticCartanSubgroupExp R` | `…RealReductive.EllipticCartanSubgroupExpProof` |
| `EllipticCartanWeylSignStatement R` | `ellipticCartanWeylSign R` | `…RealReductive.EllipticCartanWeylSignProof` |
| `CartanRootSpaceFinrankStatement R` | `cartanRootSpaceFinrank R` | this file |

The first says that, when `⁰G` is connected, the Cartan subgroup of an elliptic Cartan subalgebra
`𝔥` is the image of the exponential map on `𝔥 ∩ ⁰𝔤`. The second says that, when `⁰G` is connected,
the imaginary signature `ε_I(P, n · P)` equals `det(Ad(n)|_𝔥)` for `n` in the normalizer of
that Cartan subgroup in `⁰G`. The third is the multiplicity-one statement above.

The hypothesis `R.HasSplitRankAtMostOne` is not used. The three inputs and the reduction hold
for every `R`, whatever its split rank.

The proof uses no axiom beyond those of the theorems it applies.
