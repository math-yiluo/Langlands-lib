# The five parts of the characters of discrete series on a compact Cartan subgroup

`DiscreteSeriesCartanCharacterStatement R`, the statement S14.5 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md),
is a conjunction of five assertions under one set of hypotheses: `R` has connected real points
(so `R` is of inner type and `R₀ = R.zeroReductive hR` is the real reductive structure on `⁰G`),
`𝔥` is a θ-stable Cartan subalgebra of split rank `0` (`IsEllipticCartan`) with Cartan subgroup
`B`, `P` is a positive system of roots with ρ-cover `B̃ = R.rhoCover 𝔥 P`, and `μ` is a Haar
measure on `⁰G`. The module `DiscreteSeriesCartanCharacterReductionStatement` states each
assertion as a separate proposition about `R`. Each of the five definitions consists of these
hypotheses, in the same order and with the same binders, followed by the text of one conjunct of
`DiscreteSeriesCartanCharacterStatement`, unchanged. The definitions differ from the conjuncts
only in this way: the three definitions whose conjunct does not mention `R₀` omit the binding
`let R₀ := R.zeroReductive hR`. The Markdown page of `DiscreteSeriesCartanCharacterStatement`
explains the notation (the ρ-cover, the Weyl denominator `Δ`, the Weyl translate `w · η`, the
imaginary signature `ε_I`, the coefficient of a character, the signed numerator).

Call `δ` *admissible* for a character `χ` of `A_G` if it is a discrete series of `G` modulo
`A_G` (`IsDiscreteSeriesModuloSplit`) or a nondegenerate limit of discrete series modulo `A_G`
(`IsNondegenerateLimitModuloSplit`), with `A_G` acting by `χ⁻¹`.

## The parts

- `DiscreteSeriesCartanExpansionStatement R`, part (a): for every admissible `δ` and every
  regular character function `Θ` of `δ`, `Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on the regular
  points of `B̃` for some genuine character `η` of `B̃` and some `c ∈ ℂ`
  (`IsWeylAlternatingExpansion`). For connected `⁰G` this is Harish-Chandra's formula for the
  discrete series (Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986, Theorem 12.7,
  printed p. 436) and its continuation to the limits (Knapp 1986, §XII.7, Theorem 12.26 and its
  proof, printed pp. 460–467). For disconnected `⁰G` it also needs the passage to finitely many
  components (compare Knapp 1986, §XII.8, Proposition 12.32 and (12.78), printed pp. 470–471).
- `DiscreteSeriesCartanParameterNumeratorStatement R`, part (a′): let `⁰G` be connected, `A_G`
  act on `δ` by `χ⁻¹` for a continuous `χ`, and `Θ` be a regular character function of `δ`. If
  the restriction of `δ` to `⁰G` is the discrete series of regular parameter `λ₀` on a compact
  Cartan subalgebra `𝔱 ⊆ 𝔥` of `⁰𝔤` (`IsDiscreteSeriesOfParameter` for `R₀`), and the positive
  system of `λ₀` is the restriction to `𝔱` of a positive system `P₀` of `𝔥`, then
  `Δ Θ = (−1)^q ε_I(P₀, P) Σ_{w} ε_I(w) (w · η)` for a genuine `η` whose differential restricts to
  `λ₀` on `𝔱` (`HasSignedCartanNumerator`), with `q = ½ dim(⁰G/K)`. This is Harish-Chandra's
  formula (Harish-Chandra 1966, §41, Theorem 16; Knapp 1986, Theorem 12.7) written on `B̃`; for
  `P = P₀` the sign is `(−1)^q`.
- `LimitOfDiscreteSeriesCartanNumeratorStatement R`, part (a″): let `⁰G` be connected, `δ` be
  admissible and `Θ` a regular character function of `δ`. If the restriction of `δ` to the
  identity component of `⁰G` is the limit of discrete series `π(λ₀, Δ⁺)` of data `(𝔱, λ₀, Δ⁺)`
  (`IsLimitOfDiscreteSeries` for the identity component of `R₀`) with `𝔱 ⊆ 𝔥`, and `Δ⁺` is the
  restriction to `𝔱` of the positive system `P₀` of `𝔥`, the conclusion of (a′) holds. This is
  the character formula for the limits obtained by Zuckerman's tensoring functor (Knapp 1986,
  §XII.7, Theorem 12.26 and its proof, printed pp. 460–467).
- `DiscreteSeriesCartanVanishingStatement R`, the first half of (b): if a genuine character `η`
  of `B̃` equals its Weyl translate by an element `n` of the normalizer of `B` with
  `ε_I(P, n · P) = −1`, then the coefficient of `η` in `Δ Θ` is `0` (`IsRhoCoverCoefficient` with
  coefficient `0`) for every admissible `δ` and every regular character function `Θ` of `δ`.
- `DiscreteSeriesCartanOccurrenceStatement R`, the second half of (b): if a genuine character `η`
  of `B̃` equals none of its Weyl translates by elements of the normalizer of `B` of imaginary
  signature `−1`, then `η` has a nonzero coefficient in `Δ Θ` for some admissible `δ` and some
  regular character function `Θ` of `δ`; `δ` is a discrete series modulo `A_G` if some
  differential of `η` is a regular parameter, and a nondegenerate limit modulo `A_G` if some
  differential of `η` is singular. This is the existence half of the theory: it needs the
  existence of the discrete series of every regular parameter (Harish-Chandra 1966, §41,
  Theorem 16) and of the nondegenerate limits (Knapp 1986, Theorem 12.26).

## The two implications

- `DiscreteSeriesCartanCharacterReductionStatement R`: the five parts, at the universes `u`,
  `v`, `w` of `DiscreteSeriesCartanCharacterStatement`, imply
  `DiscreteSeriesCartanCharacterStatement R`. As the statement is the conjunction of the parts
  under their common hypotheses, the implication is formal.
- `DiscreteSeriesCartanVanishingReductionStatement R`: part (a) implies the first half of (b).
  This is the deduction in item S14.5 (b) of the design: by (a), `Δ Θ = c Σ_w ε_I(w) (w · η₁)`, so
  the coefficient of `η` is `c` times the sum of the `ε_I(w)` over the `w` with `w · η₁ = η`. If
  `w₀` fixes `η` and `ε_I(w₀) = −1`, then `w ↦ w₀ w` permutes these `w` and changes the sign of
  `ε_I(w)`, so the sum is `0`. The argument uses that the Weyl translates of a character of `B̃`
  are characters of `B̃`, that translation is an action of `W(⁰G, B)`, and that `ε_I` is a
  character of `W(⁰G, B)`.

This file states these propositions and proves none of them.

## References

- Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit determination of the
  characters*, Acta Math. 116 (1966), 1–111: §41, Theorem 16, printed p. 96.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Theorem 12.7, printed p. 436; §XII.7, Theorem 12.26 and its
  proof, printed pp. 460–467; §XII.8, Proposition 12.32 and (12.78), printed pp. 470–471.
