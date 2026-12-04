# Induced products of nonidentity shuffles

This helper of the proof of
`Langlands.AllFieldBZ.Classification.JuxtaposedSegmentSocleReverseProductStructure`
(Zelevinsky 1980, Proposition 4.6, step (1), juxtaposed case) shows that all
nonidentity shuffles of two juxtaposed runs of twists of one supercuspidal
representation give isomorphic normalized products. It restates for a
nonarchimedean local field package the corresponding results of the `p`-adic
modules `Langlands.Representation.Classification.JuxtaposedShuffleInducedIso`,
`JuxtaposedSwapFromLibrary` and `JuxtaposedNonadjacentPairIrreducible`, with the
irreducibility and swap inputs discharged by published theorems instead of
hypotheses.

Fix `r > 0`, a supercuspidal representation `A` of `GL_r`, and `q, l : ℕ`. For a
shuffle set `S ⊆ Fin (q + l)`, `shuffleFactors T A S l 0` is the family
`k ↦ ν^(e_S(k)) A`, where `e_S = shuffleExponent S l 0` places the run
`l, l+1, …, l+q-1` at the positions in `S` and the run `0, 1, …, l-1` at the
other positions. `twistedFactor T A s` is `ν^s A` as a supercuspidal
representation.

## Results

- `twist_ne_twist_one` (private): for natural numbers with `b ≠ a + 1`, the
  rank-indexed class `⟨r, [ν^b A]⟩` differs from `⟨r, ν [ν^a A]⟩`, where
  `ν [·]` is `T.supercuspidalClassRealPowerTwist r 1`.
- `rankCast_nonempty_iso`, `normalizedProduct_eq_of_shape_eq`,
  `twoBlockFactors_heq` (private): transport of products and factor families
  between `Shahidi.twoBlocks r r` on `GL_(r+r)` and `BlockShape.uniform 2 r` on
  `GL_(2*r)`.
- `nonadjacentUniformSwap`: for natural numbers with `b + 1 < a`,
  `ν^a A × ν^b A ≅ ν^b A × ν^a A` along `BlockShape.uniform 2 r`.
- `shuffle_induced_iso`: for every `S` with `#S = q` other than the identity
  shuffle `idShuffle q l = {l, …, l+q-1}`, the product of `shuffleFactors T A S l 0`
  along `BlockShape.uniform (q + l) r` is isomorphic to the product for the
  initial shuffle `initShuffle q l = {0, …, q-1}`.

## Proofs

`twist_ne_twist_one`: if the classes were equal, their second components would
be equal. With `ρ = ⟨r, hr, [A]⟩`, the class of `ν^b A` is that of
`ρ.twist b`, and `ν [ν^a A]` is that of `ρ.twist (a + 1)` by
`CuspidalDatum.twist_twist`. The published `cuspidalIntegralTwistFreeness` and
`CuspidalDatum.integralTwist_injective` give `b = a + 1`, a contradiction.

The three transport lemmas are proved by `subst` and by checking the two
indices of a two-block family.

`nonadjacentUniformSwap`: apply the published
`twoSupercuspidalNonadjacentProductIrreducible` (Zelevinsky 1980,
Proposition 1.11(a)) to `ν^a A` and `ν^b A`. Its two side conditions are
`twist_ne_twist_one` for `b ≠ a + 1` and for `a ≠ b + 1`, both consequences of
`b + 1 < a`. The product along `Shahidi.twoBlocks r r` is therefore
irreducible, and the published `irreducibleTwoFactorProductSwap` (the
irreducible two-factor case of Zelevinsky 1980, Theorem 1.9) gives the swap
there. `rankCast_nonempty_iso` moves it to the cast shape, which equals the
uniform shape by `twoBlocks_rankCast_eq_uniform`. Composing with `eqToIso` of
the two product equalities from `normalizedProduct_eq_of_shape_eq` and
`twoBlockFactors_heq` gives the isomorphism along `uniform 2 r`.

`shuffle_induced_iso`: induction with `shuffle_induction`, with motive "the
product for `S` is isomorphic to the product for the initial shuffle". The base
case is the identity isomorphism. In the step, `S` has a move `i ∈ S`,
`i + 1 ∉ S` whose exponents do not differ by exactly one. Both exponents are
natural numbers (`exists_natCast_shuffleExponent`), and
`shuffleExponent_add_one_lt_of_move` gives `e_S(i+1) + 1 < e_S(i)`. Then
`nonadjacentUniformSwap` supplies the two-factor swap and `uniform_adjacentSwap`
of `JuxtaposedSwapLifting` lifts it to the whole uniform product. The family of
`swapShuffle S i (i+1)` is the family of `S` composed with `(i i+1)`
(`shuffleExponent_swapShuffle`). Composing with the inductive isomorphism gives
the claim.
