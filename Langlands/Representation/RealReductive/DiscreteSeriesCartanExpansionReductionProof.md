# Proof of the reduction of the alternating Weyl expansion

The theorem `discreteSeriesCartanExpansionReduction` proves
`DiscreteSeriesCartanExpansionReductionStatement R` for every real reductive group `R`: parts
(a′) (`DiscreteSeriesCartanParameterNumeratorStatement`) and (a″)
(`LimitOfDiscreteSeriesCartanNumeratorStatement`) of `DiscreteSeriesCartanCharacterStatement`,
together with `DiscreteSeriesCartanDataStatement`, `LimitOfDiscreteSeriesCartanDataStatement` and
`DiscreteSeriesCartanExpansionDisconnectedStatement`, imply part (a),
`DiscreteSeriesCartanExpansionStatement`. The statements are explained on the page of the module
`DiscreteSeriesCartanExpansionReductionStatement`.

## The proof

Fix the data of part (a): `R` with connected real points, the elliptic Cartan subalgebra `𝔥`, the
positive system `P`, the Haar measure `μ` on `⁰G`, a representation `δ` that is a discrete series
or a nondegenerate limit of discrete series modulo `A_G` with `A_G` acting by `χ⁻¹`, and a regular
character function `Θ` of `δ`. The proof distinguishes three cases.

- `⁰G` is not connected. The expansion is the conclusion of
  `DiscreteSeriesCartanExpansionDisconnectedStatement`, applied to the same data.
- `⁰G` is connected and `δ` is a discrete series modulo `A_G`. `DiscreteSeriesCartanDataStatement`
  gives a Lie subalgebra `𝔱 ⊆ 𝔥` of `⁰𝔤`, a parameter `λ₀`, a measure `μ₀` and a positive system
  `P₀` of `𝔥` such that the restriction of `δ` to `⁰G` is the discrete series of parameter `λ₀` on
  `𝔱` and the positive system of `λ₀` is the restriction of `P₀`. The definition of
  `IsDiscreteSeriesModuloSplit` supplies the continuity of `χ` and the action of `A_G` by `χ⁻¹`.
  These are the hypotheses of part (a′), which gives a form `λ` on `𝔥` and
  `HasSignedCartanNumerator 𝔥 P₀ P Θ λ`: a genuine character `η` of the ρ-cover with
  `IsWeylAlternatingExpansion 𝔥 P Θ η c` for `c = (−1)^q ε_I(P₀, P)`. This `η` and this `c` are
  the witnesses of part (a).
- `⁰G` is connected and `δ` is a nondegenerate limit of discrete series modulo `A_G`.
  `LimitOfDiscreteSeriesCartanDataStatement` gives the limit data `(𝔱, λ₀, Δ⁺)` with `𝔱 ⊆ 𝔥` and a
  positive system `P₀` of `𝔥` restricting to `Δ⁺`. These are the hypotheses of part (a″), whose
  conclusion `HasSignedCartanNumerator 𝔥 P₀ P Θ λ` gives `η` and `c` as before.

The proof uses only the definitions of the statements involved; it imports nothing beyond the
statement module.
