# The intertwiner to the opposite balanced parameter

Let `F` be a nonarchimedean local field, `r > 0`, and let `σ` be a central two-cocycle of
`GL_{2r}(F)` with values in `μ_n(F)`, where `n` is nonzero in `F`, with local splitting data
`D`. Write `B = twoBlocks r r hr hr` and `L̃` for its covered Levi. For a faithful coefficient
character `ε`, an `ε`-genuine smooth representation `A` of `L̃` and `t ∈ ℝ`, write `A_t` for
the twist of `A` by `|det x₁|^{-t/2} |det x₂|^{t/2}` (`coveredLeviBlockRealPowerTwist` at
`kpBalancedExponents hr t`), and `X_t` for its normalized induction
`kpNormalizedInduction σ D hn ε B` to the cover of `GL_{2r}(F)`.

## Theorem

`exists_kpBalancedInductionMap_of_cuspidal` fixes `s ∈ ℝ` and assumes:

- `A` is irreducible;
- `A` is isomorphic to its Weyl conjugate `(kpEqualBlockWeylConjugate σ D hn hr).obj A`;
- every twist `A_t` is quasicuspidal on the Levi (`IsKPLeviQuasicuspidal σ D hn B`).

It concludes that some intertwining map `X_s → X_{-s}` is nonzero on some vector.

## Proof

Real power twists preserve irreducibility, so `A_s` and `A_{-s}` are irreducible. Let `J` be
the normalized Jacquet module, along the standard parabolic of `B`, of the normalized induction
of `A_s`. By `kpEqualBlockCuspidalJacquet_length_and_subquotient`, applied with the published
covered geometric lemma `kpLeviCuspidalGeometricLemma`, `J` has length at most two and the Weyl
conjugate of `A_s` is a subquotient of `J`. By `kpBalancedWeylIso`, the Weyl conjugate of `A_s`
is isomorphic to `A_{-s}`, so `A_{-s}` is a subquotient of `J`. The comparison
`normalizedInductionIso` transfers the length bound and the subquotient to the Jacquet module of
the semidirect-product normalized induction. Length at most two makes that module of finite
length.

The equal-block shape is the root shape of `BlockShape.leviRootSubsetEquiv (2r) B`. After
substitution of the shape, the covered cuspidal splitting theorem `kpLeviCuspidalSplitting`
(with `isKPStandardCuspidal_of_isKPLeviQuasicuspidal` to convert the hypothesis) makes the
irreducible quasicuspidal subquotient `A_{-s}` a quotient: there is a surjection
`q : J → A_{-s}`. It is nonzero because `A_{-s}` has a nonzero vector. First adjointness
(`FirstAdjointness.equiv`) turns `q` into a nonzero intertwiner from the induction of `A_s` to
the induction of `A_{-s}`. Conjugating by the comparisons with `kpNormalizedInduction` gives a
map `X_s → X_{-s}` that is nonzero on some vector.

Kaplan, Lapid and Zou, "Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field" (Represent. Theory 27, 2023),
deduce the existence of a positive reducibility point in the proof of Proposition 6.10(2),
p. 1081, from their Theorem 6.2 and Zelevinsky's continuation argument. Here the nonzero map
to the opposite parameter needed by that continuation argument is produced instead from the
covered geometric lemma and cuspidal splitting. The statement above is an internal step and is
not stated in the paper.
