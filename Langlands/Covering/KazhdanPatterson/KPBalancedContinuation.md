# Unitarity continuation for the covered balanced family

Let `F` be a nonarchimedean local field, `r > 0`, and let `σ` be a central two-cocycle of
`GL_{2r}(F)` with values in `μ_n(F)`, where `n` is nonzero in `F`, with local splitting data
`D`. Write `B` for the equal-block shape `(r, r)` and `L̃` for its covered Levi. Fix a faithful
coefficient character `ε` and an `ε`-genuine smooth representation `A` of `L̃`. For `s ∈ ℝ`,
`Q_ε(s)` is the twist by the block real power character with the balanced exponents
`kpBalancedExponents hr s = (-s/2, s/2)`, that is, by `|det g₁|^{-s/2} |det g₂|^{s/2}`, and
`X s` is the normalized induction `kpNormalizedInduction σ D hn ε B` of `Q_ε(s) A`.

## Definition

`kpBalancedZeroIso hr σ D ε A` is the isomorphism of smooth representations
`(Q_ε(0) A).obj ≅ A.obj`. Both exponents are zero at `s = 0`, so the twisting character is
trivial and the two representations have the same underlying action.

## Theorem

`exists_pos_reducible_kpBalanced_of_opposite_map` assumes:

- `A` is irreducible and admissible and has an invariant positive Hermitian form;
- the normalized induction of `A` itself (the square at `s = 0`) is irreducible;
- for every `s > 0` some intertwining map `X s → X (-s)` is nonzero on some vector.

It concludes that some `s > 0` has `X s` reducible.

## Proof

Suppose instead that `X s` is irreducible for every `s > 0`. The published growth theorem
`exists_pos_not_isUnitarizable_kpBalancedTwist` gives some `s > 0` with `X s` not
unitarizable, so it suffices to show that every `X t` with `t ≥ 0` is unitarizable.

The covered parabolic `P = M ⋉ U` of `B` has compact quotient, and `U` is unimodular. Take the
height `H = kpExponentHeight σ D hn B _ (kpBalancedExponents hr 1)`. Let `τ` be the normalized
inducing representation of `P` built from `A`, and let `π t` be smooth induction of the
`t`-th real power twist of `τ` by the height modulus. By
`realPowerCharacter_kpParabolicExponentModulus`, the `t`-th power of the height modulus is the
block character with exponents `t · (-1/2, 1/2) = (-t/2, t/2)` inflated along the Levi
projection. Hence the twisted `τ` is the inducing representation of `Q_ε(t) A`. Together
with the comparison `normalizedInductionIso` of the trivial-character induction and normalized
induction, this gives an equivalence `E t : π t ≃ X t` for every real `t`.

Each `π t` is admissible: block real power twists preserve admissibility, the normalized
induction of an admissible representation is admissible
(`isAdmissible_kpNormalizedInduction`), and `E t` transfers it. For `t ≥ 0`, `π t` is
irreducible: at `t = 0` because `X 0` is the normalized induction of `A` through
`kpBalancedZeroIso`, and for `t > 0` by the contrary assumption. For `t > 0` the given nonzero map
`X t → X (-t)`, conjugated by `E t` and `E (-t)`, is a nonzero intertwiner `π t → π (-t)`. At
`t = 0` the identity map is one, applied to a nonzero vector, which exists because the
irreducible `π 0` is a simple module.

`normalizedInduction_unitarizable_of_opposite_power_map`, applied on the preconnected set
`[0, ∞)` with the unimodularity of the cover (`kpCover_modularCharacter`) and the modular
character comparison for the covered parabolic, makes every `π t` with `t ≥ 0` unitarizable. In
particular `X s` is unitarizable through `E s`, a contradiction.

This follows the continuation step in the proof of Proposition 1.11 of Zelevinsky, *Induced
representations of reductive p-adic groups II*, Ann. Sci. ÉNS 13 (1980), p. 175, carried out on
the actual covered parabolic with its compact quotient. Kaplan, Lapid and Zou (Represent.
Theory 27, 2023) use Zelevinsky's argument in the proof of their Proposition 6.10(2), p. 1081.
The formulation above, with the opposite-map hypothesis, is the internal step used here.
