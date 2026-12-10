# Proof of `DiscreteSeriesCartanParameterNumeratorReductionStatement`

Module: `Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionProof`.

`discreteSeriesCartanParameterNumeratorReduction R :
DiscreteSeriesCartanParameterNumeratorReductionStatement.{u, v, w} R` proves, for every
`R : RealReductiveGroup 𝔸 G`, the statement of
`Langlands.Representation.RealReductive.DiscreteSeriesCartanParameterReductionStatement`:

- `EllipticCartanSubgroupExpStatement R` (the Cartan subgroup `B` of an elliptic Cartan
  subalgebra `𝔥` is `exp(𝔥 ∩ ⁰𝔤)` when `⁰G` is connected),
- `EllipticCartanWeylSignStatement R` (`ε_I(P, n · P) = det(Ad(n)|_𝔥)` for `n` in the normalizer
  of `B` in `⁰G`), and
- `CartanRootSpaceFinrankStatement R` (the root spaces of a θ-stable Cartan subalgebra are
  one-dimensional)

together imply `DiscreteSeriesCartanParameterNumeratorStatement R`, part (a′) of
`DiscreteSeriesCartanCharacterStatement`: Harish-Chandra's character formula for the discrete
series of a regular parameter on a compact Cartan subgroup (Harish-Chandra 1966, §41,
Theorem 16, printed p. 96; Knapp 1986, Theorem 12.7, printed p. 436), written as the signed
alternating sum `Δ Θ = (−1)^q ε_I(P₀, P) Σ_w ε_I(w) (w · η)` on the ρ-cover of `B`
(`HasSignedCartanNumerator`).

The theorem uses the three statements as hypotheses. This file does not prove them, so it does
not prove `DiscreteSeriesCartanParameterNumeratorStatement R` outright. The proof uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

## The proof

Let `⁰G` be connected, `R₀ = R.zeroReductive hR` the real reductive structure on `⁰G`, `𝔥` an
elliptic Cartan subalgebra with positive system `P`, `δ` a Hilbert representation on which
`A_G` acts by `χ⁻¹` with `χ` continuous, and `Θ` a regular character function of `δ` for `R`, `χ`
and a Haar measure on `⁰G`. Let `𝔱 ⊆ 𝔥` be a Cartan subalgebra of `⁰𝔤` and `λ₀` a regular
parameter such that `R₀.IsDiscreteSeriesOfParameter 𝔱 λ₀ μ₀ (δ.restrict R.zeroGroup)` holds,
and let the positive system of `λ₀` be the set of restrictions to `𝔱` of a positive system `P₀`
of the roots of `𝔥`.

1. **The formula on `⁰G`.** By definition, `IsDiscreteSeriesOfParameter` provides that `𝔱` is
   a compact Cartan subalgebra of `⁰𝔤` and a regular character function `Θ₀` of `δ|⁰G` for
   `R₀` that satisfies Harish-Chandra's formula `IsDiscreteSeriesCharacterFormula` on the
   compact Cartan subgroup `B₀` of `𝔱`: characters `ξ_w` of `B₀` with differential
   `n · λ₀ − ρ`, signs `d(w) = det(Ad(n)|_𝔱)`, and the characters `ζ_α` by which `B₀` acts on the
   root spaces of `−α`.
2. **From `Θ₀` to `Θ`.** The formula evaluates the character function only at elements `g`
   that are regular for `R₀`, and these are regular for `R` (`isRegular_zeroReductive_iff`).
   At such elements `Θ g = Θ₀ g` (`eq_of_isRegularCharacterFunction_zeroReductive`, module
   `ZeroReductiveRegularCharacter`). So the restriction of `Θ` to `⁰G` satisfies the same
   formula; in the terms of `LimitOfDiscreteSeriesCartanNumeratorReductionStatement`, it
   satisfies `R₀.IsCompactCartanCharacterFormula 𝔱 λ₀ (R₀.positiveRootsOfForm 𝔱 λ₀)`.
3. **On the ρ-cover.** `zeroGroupNumeratorTranscription R hI1 hI2 hI3` (module
   `ZeroGroupNumeratorTranscription`) turns this formula into `HasSignedCartanNumerator` for
   `Θ` on the ρ-cover of `B` for `P`, which is the conclusion of (a′).

## Modules of the proof

The following modules prove the steps; each has its own page.

- `Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter`: regular character
  functions of `π` for `R` and of `π|⁰G` for `R₀` agree at regular elements.
- `Langlands.Representation.RealReductive.EllipticCartanStructure`: `𝔥 = (𝔥 ∩ ⁰𝔤) + 𝔞_G`;
  for connected `⁰G` the Cartan subgroup of `𝔥` is `R₀.compactCartanSubgroup 𝔱`, the
  centralizer of `𝔱` in the identity component of `⁰G`; every element of `⁰G` commuting with
  the Cartan subgroup of `𝔥` belongs to it.
- `Langlands.Representation.RealReductive.EllipticRhoCover`: the roots of an elliptic Cartan
  subalgebra are imaginary, `ε_I(P, P') = (−1)^{#(P' \ P)}`, and Weyl denominators of two
  positive systems under the identification of their ρ-covers.
- `Langlands.Representation.RealReductive.CartanRootCharacterExp`: `ξ_α(exp Y) = e^{α(Y)}` for
  `Y ∈ 𝔥 ∩ ⁰𝔤` when the root space of `α` is one-dimensional.
- `Langlands.Representation.RealReductive.CartanSubgroupRegular`: elements of a Cartan subgroup
  with `ξ_α(h) ≠ 1` for all positive roots are regular.
- `Langlands.Representation.RealReductive.EllipticRhoCoverExpansion`: a character formula on `B`
  indexed by the Weyl group, with signs `ε_I(w)`, gives the signed numerator on the ρ-cover.
- `Langlands.Representation.RealReductive.ZeroReductiveCompactCartan`: comparison of the data of
  `𝔱` for `R₀` with those of `𝔥` for `R` (roots, Cartan subgroups, Weyl groups,
  `det(Ad(n)|_𝔥) = det(Ad(n)|_𝔱)`, the sign exponent `q`).
- `Langlands.Representation.RealReductive.ZeroGroupNumeratorTranscription`: the formula
  `IsCompactCartanCharacterFormula` on `⁰G` gives the signed numerator on the ρ-cover of `G`.
