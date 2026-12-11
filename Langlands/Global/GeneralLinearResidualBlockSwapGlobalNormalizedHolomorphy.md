# Holomorphy of the global normalized block-swap value

In §III.1 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
p. 650, the global intertwining operator is factored as `M = r N`. Here `r` is the global
normalizing scalar and `N` is the normalized operator, the product of the local normalized
operators. The local normalized operator `N(w, ·)` is a well-defined family of operators that
does not depend on how it is presented (§I.1, p. 607). So `N` is holomorphic at every
parameter at which all the local normalized operators are holomorphic.

For the interchange of the two blocks of `GL_{r+1} × GL_{t+1}`, the Library module
`GeneralLinearResidualBlockSwapGlobalNormalization` defines the global normalized value
`blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf`. It is an explicit
quotient built from chosen normalized presentations: `Q v` at the finite places `v ∈ S` and
`P i` at the infinite places `i`. The module `GeneralLinearResidualBlockSwapGlobalNormalizedMeromorphy`
proves that this value is meromorphic in `s`, and analytic where the chosen presentations are
regular. This module proves two further facts:

1. the value does not depend on the chosen presentations wherever both denominators are
   nonzero;
2. the value has a removable singularity at every point `z₀` at which all local normalized
   operators are holomorphic, even when the chosen presentations are not regular at `z₀`.

The setting and notation are those of `GeneralLinearResidualBlockSwapGlobalNormalization`: a
number field `F` with compact adele quotient, spectral presentations `D`, `Dd` of the two
cuspidal realizations, a finite set `S` of finite places, and the two-block archimedean
representations `π i` at the infinite places `i`, with block models `e₀`, `e₁`.

## Scaling the normalized joint sum

- `BlockSwapHolomorphy.linearMap_apply_eq_mul`: if `x = a • y`, a linear map `Φ` into functions
  satisfies `Φ x p = a * Φ y p`.
- `blockSwapNormalizedJointSum_smul`: scaling the place vectors `Y j v` by `c v` and the
  archimedean vectors `Z j i` by `c' i` multiplies `blockSwapNormalizedJointSum` by
  `(∏ v, c v) * (∏ i, c' i)`. Both tensor products are multilinear
  (`MultilinearMap.map_smul_univ`), and the sum is linear in each of its terms.
- `BlockSwapHolomorphy.smul_map_eq` and `BlockSwapHolomorphy.intertwining_smul_apply_eq`: an
  identity `c • a = d • b` is preserved by a linear map, and an identity `c • f₁ = d • f₂` of
  intertwining maps holds at every vector.

## Cross identities of two presentations

Two normalized presentations `Q`, `Q'` of the same normalized operator have the same value
wherever both are regular. Before regularity is assumed, this says that their cleared numerators
satisfy the cross identity `Q'.den • Q.num = Q.den • Q'.num`.

- `padicNormalizedValue_cross v P₀ P₁ h₀ h₁ ψv ν Q Q' hQ hQ'`: at a finite place `v`, let `P₀`,
  `P₁` be smooth representations of `GL_{r+1}` and `GL_{t+1}`, read for the canonical topology
  of the completion. If `Q` and `Q'` both present the normalized operator of the interchange of
  the two blocks for the self-dual Haar measure `ν` of `ψv`
  (`Langlands.NormalizedIntertwining.IsNormalizedPresentation`), then
  `Q'.den • (value of Q) = Q.den • (value of Q')` for `padicNormalizedValue` at every `s`, `y`
  and source vector `f`. This is the cross identity of the cleared numerators of two normalized
  presentations, `Langlands.NormalizedIntertwining.normalizedPresentation_cross_eq` (module
  `Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness`), at the balanced
  parameter, applied to the vector `f`.
- `finiteBlockSwapNormalizedValues_cross`: the same identity for the place vectors
  `finiteBlockSwapNormalizedValues D Dd S Q v s y f` at the places of `S`.
- `archimedeanBlockSwapNormalizedOperators_cross P P' h`: if at every infinite place
  `(P' i).den x • (P i).num x = (P i).den x • (P' i).num x` for all `x`, the same identity holds
  for the open-cell operators `archimedeanBlockSwapNormalizedOperators` at `placeParameter r t s`.

## The global cross identity

- `blockSwapFlatNormalizedSum_cross`: let `Q v`, `Q' v` both present the normalized operator at
  every place of `S`, and let `P`, `P'` satisfy the archimedean cross identities. Then
  `blockSwapGlobalNormalizingDenominator D Dd S Q' P' s` times the flat normalized sum of
  `(Q, P)` equals `blockSwapGlobalNormalizingDenominator D Dd S Q P s` times the flat normalized
  sum of `(Q', P')`. Both sides are rewritten by `blockSwapNormalizedJointSum_smul`. They then
  agree term by term by the finite and archimedean cross identities.
- `BlockSwapHolomorphy.div_eq_div_of_cross`: for complex numbers with `b * A = a * B`, `a ≠ 0`
  and `b ≠ 0`, `X * (Y * (H * (C * A))) / a = X * (Y * (H * (C * B))) / b`.
- `blockSwapGlobalNormalizedValue_eq_of_cross`: under the hypotheses of
  `blockSwapFlatNormalizedSum_cross`, at every `s` at which the normalizing denominators of both
  systems `(Q, P)` and `(Q', P')` are nonzero, the global normalized values of the two systems
  agree. The global value is the quotient of the numerator factors and the flat sum by the
  normalizing denominator, so this is `div_eq_div_of_cross` applied to the global cross
  identity.

## Holomorphy at points of holomorphy of the local operators

`IsBlockSwapLocalNormalizedHolomorphicAt D Dd S ψv ν π a z₀` is the proposition that all local
normalized operators of the interchange of the two blocks are holomorphic at `z₀`:

- at every place `v` of `S`, the normalized operator of the two blocks of the local factors of
  `D` and `Dd` at `v`, for `ψv v` and its self-dual measure `ν v`, is holomorphic at the balanced
  parameter `![z₀ / 2, -(z₀ / 2)]`
  (`Langlands.NormalizedIntertwining.IsNormalizedHolomorphicAt`);
- at every infinite place `i`, the normalized operator of the blocks `π i`, for the standard
  parameter system `standardPlaceSystem i` and the additive character of the unit `a i`, is
  holomorphic at `placeParameter r t z₀`
  (`Langlands.NormalizedIntertwining.Archimedean.IsNormalizedHolomorphicAt`).

In both cases holomorphy at a point means that some normalized presentation is regular there,
that is, its denominator does not vanish there.

`exists_analyticAt_eventuallyEq_blockSwapGlobalNormalizedValue S hI₀ hA₀ hI₁ hA₁ ψv ν L ε Q₀ Q hQ
P hadm a hP huniq μS μ cf κ g Λ f_fin f_inf z₀ hz` has these hypotheses:

- the local components of `D` and `Dd` at the places of `S` are irreducible and admissible
  (`hI₀`, `hA₀`, `hI₁`, `hA₁`);
- `Q` is a finite normalized presentation with unnormalized presentations `Q₀` and local factors
  `L`, `ε` (`IsFiniteBlockSwapNormalizedPresentation`, `hQ`);
- the permuted blocks at the infinite places are admissible `(𝔤, K)`-modules (`hadm`);
- every `P i` is a normalized presentation for `standardPlaceSystem i` and the unit `a i` (`hP`);
- at every infinite place, any two choices `ds`, `ds'` of Langlands parameters of the blocks
  `π i` give the same normalizing numerator and the same normalizing denominator (`huniq`);
- `IsBlockSwapLocalNormalizedHolomorphicAt D Dd S ψv ν π a z₀` (`hz`).

The local Haar measures, the constants, the point `g` and the flat data are arbitrary. The
conclusion is that there is a function `G` analytic at `z₀` that agrees with
`s ↦ blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf` on a punctured
neighbourhood of `z₀` (`=ᶠ[𝓝[≠] z₀]`). So the value has a removable singularity at `z₀`, and
`G z₀` is its holomorphic value there.

### Proof

1. From `hz`, choose at every place of `S` a normalized presentation `Q' v` that is regular at
   the balanced parameter of `z₀`. Unfolding `IsNormalizedPresentation`, choose also its local
   factors and unnormalized presentation, so that `Q'` satisfies
   `IsFiniteBlockSwapNormalizedPresentation`. In the same way choose at every infinite place a
   normalized presentation `P' i` regular at `placeParameter r t z₀`.
2. The Library theorem
   `Langlands.NormalizedIntertwining.Archimedean.normalizedPresentation_cross_eq_of_factors_eq`
   gives the archimedean cross identities between `P i` and `P' i`. It uses `huniq` and the
   entire pair `ε`-factors of the standard systems (`differentiable_standardPlaceSystem_pairEpsilon`).
3. By `blockSwapGlobalNormalizingDenominator_ne_zero` and continuity, the denominator of
   `(Q', P')` is nonzero near `z₀`.
4. The denominator of `(Q, P)` is entire, so either it vanishes near `z₀` or it is nonzero on a
   punctured neighbourhood of `z₀` (`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`).
   - If it vanishes near `z₀`, the value is a quotient by zero, hence zero, near `z₀`, and
     `G = 0`.
   - Otherwise `G` is the global normalized value of `(Q', P')`. It is analytic at `z₀` by
     `meromorphic_blockSwapGlobalNormalizedValue`, and it agrees with the value of `(Q, P)` on
     a punctured neighbourhood of `z₀` by `blockSwapGlobalNormalizedValue_eq_of_cross`.
