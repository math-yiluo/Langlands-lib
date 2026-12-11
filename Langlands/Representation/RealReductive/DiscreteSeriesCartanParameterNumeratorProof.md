# Proof of `DiscreteSeriesCartanParameterNumeratorStatement`

Module: `Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterNumeratorProof`.

## Statement proved

`discreteSeriesCartanParameterNumerator R :
DiscreteSeriesCartanParameterNumeratorStatement.{u, v, w} R`, for every
`R : RealReductiveGroup 𝔸 G`. This is part (a′) of `DiscreteSeriesCartanCharacterStatement`
(module `Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionStatement`):
Harish-Chandra's character formula on a compact Cartan subgroup for the discrete series of a
regular parameter (Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986,
Theorem 12.7, printed p. 436).

In words: let the real points be connected and `⁰G` be connected. Let `𝔥` be an elliptic Cartan
subalgebra with Cartan subgroup `B` and positive system `P`. Let `δ` be a Hilbert representation
on which `A_G` acts by `χ⁻¹` for a continuous character `χ`, with regular character function `Θ`.
Suppose the restriction of `δ` to `⁰G` is the discrete series of a regular parameter `λ₀` on a
compact Cartan subalgebra `𝔱 ⊆ 𝔥` of `⁰𝔤` (`IsDiscreteSeriesOfParameter`), and the positive
system of `λ₀` consists of the restrictions to
`𝔱` of a positive system `P₀` of the roots of `𝔥`. Then, on the regular points of the ρ-cover
of `B`,

`Δ Θ = (−1)^q ε_I(P₀, P) Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)`

for a genuine character `η` of the cover whose differential restricts to `λ₀` on `𝔱`
(`HasSignedCartanNumerator`).

## The proof

The proof is the same as that of `discreteSeriesCartanParameterNumeratorRankOne`
(module `Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterNumeratorRankOneProof`),
without the split-rank hypothesis. `discreteSeriesCartanParameterNumeratorReduction R`
(module `Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionProof`)
derives `DiscreteSeriesCartanParameterNumeratorStatement R` from three statements about `R`, and
three theorems prove them for every `R`:

- `EllipticCartanSubgroupExpStatement R`: `ellipticCartanSubgroupExp R`
  (module `…RealReductive.EllipticCartanSubgroupExpProof`);
- `EllipticCartanWeylSignStatement R`: `ellipticCartanWeylSign R`
  (module `…RealReductive.EllipticCartanWeylSignProof`);
- `CartanRootSpaceFinrankStatement R`: `cartanRootSpaceFinrank R` (module
  `…RealReductive.CartanRootSpaceFinrankProof`, from
  `RealReductiveGroup.finrank_cartanRootSpace_eq_one`).

The proof uses no axiom beyond those of the theorems it applies.
