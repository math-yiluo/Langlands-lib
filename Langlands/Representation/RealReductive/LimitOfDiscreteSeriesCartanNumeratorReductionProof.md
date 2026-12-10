# Proof of the reduction of part (a″) to the character formula of a limit

The module `LimitOfDiscreteSeriesCartanNumeratorReductionProof` proves the two reductions stated
in `LimitOfDiscreteSeriesCartanNumeratorReductionStatement` (see its Markdown page for the
statements and their sources).

## Declarations

- `connectedSpace_connectedComponentOfOne H`: the identity component
  `Subgroup.connectedComponentOfOne H` of a topological group `H` is a connected space, as the
  connected component of `1` is connected (`isConnected_connectedComponent`).
- `limitOfDiscreteSeriesCartanNumeratorReduction R` proves
  `LimitOfDiscreteSeriesCartanNumeratorReductionStatement R`.
- `limitOfDiscreteSeriesCartanNumeratorRankOneReduction R` proves
  `LimitOfDiscreteSeriesCartanNumeratorRankOneReductionStatement R`.

## The proof

Take the hypotheses of part (a″): `R` with connected real points, the elliptic Cartan
subalgebra `𝔥` with positive system `P`, a Haar measure `μ` on a connected `⁰G`, a
representation `δ` that is a discrete series or a nondegenerate limit of discrete series modulo
`A_G` for the character `χ`, a regular character function `Θ` of `δ`, and limit data
`(𝔱, λ₀, Δ)` on the identity component `G'` of `⁰G` with `𝔱 ⊆ 𝔥` and `Δ` the restriction of a
positive system `P₀` of `𝔥`.

1. In both cases of the admissibility hypothesis, `χ` is continuous and `A_G` acts on `δ` by
   `χ⁻¹`: these are conjuncts of `IsDiscreteSeriesModuloSplit` and of
   `IsNondegenerateLimitModuloSplit`.
2. `IdentityComponentRegularCharacterTransferStatement R` then gives a Haar measure `μ'` on the
   group `⁰G'` of `G'`, a character `χ'` of its split component, and the fact that `Θ` read on
   `⁰G'` is a regular character function of the restriction of `δ` to `G'`.
3. `G'` is connected (`connectedSpace_connectedComponentOfOne`), and the restriction of `δ` to
   `G'` is the limit of data `(𝔱, λ₀, Δ)`. So
   `LimitOfDiscreteSeriesCompactCartanCharacterStatement` for `R₀.identityComponent` gives
   `IsCompactCartanCharacterFormula 𝔱 λ₀ Δ` for `Θ` read on `⁰G'`.
4. `LimitOfDiscreteSeriesNumeratorTranscriptionStatement R`, applied with the facts that `𝔱` is
   a compact Cartan subalgebra and `Δ` a positive system (both parts of
   `IsLimitOfDiscreteSeries`), turns this formula into the conclusion of part (a″): a form `λ`
   on `𝔥` restricting to `λ₀` on `𝔱` with `HasSignedCartanNumerator 𝔥 P₀ P Θ λ`.

The form for split rank at most one applies
`LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement R` to the hypothesis
`HasSplitRankAtMostOne` and then the general reduction.
