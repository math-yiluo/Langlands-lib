# Proof of the reduction of MW Lemma I.4 (i) to the simplicity of its poles

This module proves `DiscretePairPoleReductionStatement` as the theorem
`discretePairPoleReduction`. The normalized cocycle relation
(`NormalizedCocycleStatement`), the holomorphy of normalized operators
for tempered blocks (`TemperedHolomorphyStatement`), the description of
the Langlands quotient as the image of the longest normalized operator
(`LanglandsQuotientImageStatement`) and the simplicity of the poles
(`DiscretePairSimplePoleStatement`) together imply
`DiscretePairPoleStatement`. That statement is part (i) of the Lemma in
§I.4 of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*
(Ann. Sci. ÉNS 22 (1989)), printed pp. 611–612, for two
square-integrable blocks over a p-adic field.

The four inputs are hypotheses of the theorem. This file does not prove
them.

## Notation

Let `π = (π_0, π_1)` be two irreducible, unitarizable blocks that are
square-integrable modulo the centre, with segments `Δ`, `Δ'` of lengths
`m = 2t + 1`, `m' = 2t' + 1` and unitarizable supercuspidal centres `ρ`,
`ρ'`, such that `π_0` and `π_1` are the heads of `Δ` and `Δ'`. Let
`σ = (0 1)`, `s ∈ ℂ²`, `s₀ = s_0 − s_1`, and let `P` be MW's condition:
`ρ'` has the rank of `ρ` and is isomorphic to `|det|^(i Im s₀) ⊗ ρ`,
`Re s₀ − (t + t') ∈ ℤ` and `−(1 + t + t') ≤ Re s₀ < −|t − t'|`.
The blocks are admissible, since irreducible smooth representations of
`GL_n(F)` are admissible
(`Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible`).

## Auxiliary results

`adjacentSwap_normalizedHolomorphic_of_isIrreducible` is the argument of
MW §I.2, Lemma (ii), for one adjacent transposition `(i j)` of
irreducible, admissible, square-integrable blocks at a point `s` with
`Re(s_i − s_j) < 0`. Its hypothesis is the irreducibility of `I(σπ, t')`
at the exchanged slice point, `t' = σ(t)` with `t_i = s_i − s_j` and
`t_k = 0` otherwise; under it, `N((i j), π, ·)` is holomorphic at `s`.
The proof is the proof of
`adjacentSwap_normalizedHolomorphic_of_neg_one_lt` in
`Langlands.Representation.NormalizedIntertwining.AdjacentStripHolomorphy`,
with this hypothesis in place of the irreducibility in a strip of width
one: take a normalized slice presentation whose denominator vanishes at
`z₀ = s_i − s_j` and extend it to a normalized presentation `R`; the
tempered statement for the exchanged blocks gives a presentation `Q`
with nonzero, hence injective, value out of the irreducible
`I(σπ, t')`; the cocycle relation for `(i j)` composed with itself and a
presentation of the identity then force the slice numerator to vanish at
`z₀`. The point cancellation of the adjacent slice
(`RationalFamily.exists_regularAdjacentSlice_of_vanishing`) gives a
normalized slice presentation regular at `z₀`, whose extension is
regular at `s`.

Section `TwoBlocks` specializes Zelevinsky's criterion
(`induced_isIrreducible_iff_not_isLinked_pair` in
`Langlands.Representation.NormalizedIntertwining.DiscretePairLinkage`)
to the segments `pairSegments T Δ Δ' = (Δ, Δ')` of the two blocks:

- `twoBlocks_swapSlice_isIrreducible`: if `ν^(s_0 − s_1) Δ` and `Δ'` are
  not linked, then `I(σπ, σ(s_0 − s_1, 0))` is irreducible.
- `twoBlocks_doubleSwap_not_isIrreducible`: if `ν^(s_0) Δ` and
  `ν^(s_1) Δ'` are linked, then `I(wσπ, wσs)` is reducible, where `w` is
  the order reversal of the two permuted blocks.

## Proof of `discretePairPoleReduction`

By `isLinked_complexTwistSegment_iff`, for `a − b = s₀` with
`Re s₀ < 0` the twisted segments `ν^a Δ` and `ν^b Δ'` are linked exactly
when `P` holds.

*`P` fails.* If `Re s₀ ≥ 0`, the blocks are tempered (square-integrable
blocks are tempered, `Unramified.isTempered_of_isSquareIntegrable`), the
only inversion of `σ` is `(0, 1)`
(`permutationInversions_adjacentSwap`), and the tempered statement gives
holomorphy at `s`. If `Re s₀ < 0`, then `ν^(s₀) Δ` and `ν^0 Δ'` are not
linked, so `twoBlocks_swapSlice_isIrreducible` gives the irreducibility
needed by `adjacentSwap_normalizedHolomorphic_of_isIrreducible`, which
gives holomorphy at `s`.

*`P` holds.* Then `Re s₀ < −|t − t'| ≤ 0`, and `ν^(s_0) Δ`, `ν^(s_1) Δ'`
are linked. Suppose a normalized presentation `R` of `N(σ, π, ·)` is
regular at `s`. The real parts of the permuted parameter `σs` are non-increasing, so
`LanglandsQuotientImageStatement`, applied to the blocks `σπ` at `σs`,
gives a presentation `Q` of the longest operator `N(w, σπ, ·)` regular at
`σs`, the range of whose value is irreducible. Since `wσ = 1`, the
cocycle relation makes the composite `Q(σs) ∘ R(s)` bijective
(`bijective_comp_of_product_eq_one`), so `Q(σs)` is surjective. A
surjective intertwining map with irreducible range has an irreducible
target (`isIrreducible_of_surjective_of_isIrreducible_range`), so
`I(wσπ, wσs)` is irreducible, contradicting
`twoBlocks_doubleSwap_not_isIrreducible`. Hence `N(σ, π, ·)` is not
holomorphic at `s`, and `DiscretePairSimplePoleStatement` gives the
simplicity clause.

In MW pp. 611–612 the location of the poles rests on MW §I.2, Lemma and
on Zelevinsky's irreducibility criterion (Zelevinsky, *Induced
representations of reductive p-adic groups II*, Ann. Sci. ÉNS 13 (1980),
Theorem 9.7); the proof above uses these two ingredients in the form
stated in this module and in `DiscretePairLinkage`.
