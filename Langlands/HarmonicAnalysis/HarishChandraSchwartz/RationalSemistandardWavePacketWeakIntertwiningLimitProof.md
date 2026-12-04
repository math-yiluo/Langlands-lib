# Proof of the limit of the regularized weak intertwining sum

This module proves `CommonLeviRegularizedWeakIntertwiningLimitStatement` as
`commonLeviRegularizedWeakIntertwiningLimit`. This is the right-hand limit at zero of the
density-weighted Weyl sum of regularized weak intertwining terms in Waldspurger, *La formule de
Plancherel pour les groupes p-adiques*, VI.4.1(ii), equation (10) and the identification on
printed p. 313. At almost every orbit point `ω` the sum tends to
`γ(G|M) c(G|M)²` times the sum of the Levi coefficients of the normalized comparisons at the
pair of identities.

## On a regular representative

`tendsto_componentDensity_mul_fiber_of_regular` fixes a compact Weyl lift `n` and an orbit
representative `A` satisfying `RegularRepresentative`. This gives three full-domain
continuations on the inducing object `B` of `A` conjugated by the point of `n`: one of the forward
compact operator, regular at the trivial parameter, and one of each operator of the dual round
trip, regular at its inverse. The theorem also takes a special compact `L` equal to all the
compacts in the data (`SourceCompactCompatibility`). The density at the class of `A` times the
density-free fiber `regularizedWeakIntertwiningFiber` then tends, as `ε` decreases to `0`, to
`sourceWeylScale` at `L` times `constantTermWeylFiber` at the pair of identities.

The proof assembles four results.

- The Iwasawa decompositions of the comparison compact for the target parabolic and its
  opposite come from the target parabolic data and from the opposite parabolic of the
  comparison data. `oppositeIndex_pointSubgroups` identifies the latter with the opposite of the
  target cocharacter. `OppositeScalarData.nonempty_pullback` gives opposite scalar data `Ps` for
  the target cocharacter on `B` changed to it, using the square-integrable normalization of the
  conjugated representative.
- `componentDensity_eq_targetScalar` writes the density at the class of `A` as the Plancherel
  constant times the value at the trivial character of the reciprocal canonical scalar of `Ps`.
- `targetScalar_unitaryValue_mul_roundTrip` gives a compact vector `u` and a functional `ℓ` with
  `ℓ u = 1`. With them, this value times the round-trip coefficient `j` of the two dual
  continuations at the trivial character is `1`.
- `tendsto_regularizedWeakIntertwiningFiber_of_regularGerm`, with the same `u` and `ℓ`, gives the
  limit of the fiber as `γ⁻¹ j` times the normalized coefficient, where `γ` is the source
  gamma constant at the comparison compact.

`gammaReal_congr` and `SourceConstants.plancherelDensityConstant_congr` move `γ` and the
Plancherel constant to `L`. `gammaReal_mul_cReal_sq` identifies `γ⁻¹` times the Plancherel
constant with `γ c²`, which is `sourceWeylScale`. The limit is then the given one multiplied by
the density. The final scalar equality is the identity
`g⁻¹ c X = c v (g⁻¹ j X)` whenever `v j = 1` (`inv_mul_mul_eq_of_mul_eq_one`).

`tendsto_componentDensity_mul_term_of_regular` restates this at an orbit point `ω`, with the
representative chosen by `Classical.choose` in the definitions of
`commonLeviRegularizedWeakIntertwiningTerm` and `constantTermWeylOrbit`.

## Almost every orbit point

The quotient `W` of the Weyl sum is finite by `finite_relativeWeylGroup`. For each `w ∈ W`,
`ae_regularRepresentative` shows that the chosen representative of almost every orbit point is
regular for the lift of `w`. Since `W` is finite, almost every `ω` is regular for every lift at
once (`ae_all_iff`). At such an `ω`, the density-weighted Weyl sum is a finite sum of terms whose
limits are given above. `tendsto_finsetSum` and `Finset.smul_sum` give the stated limit.

The module raises the heartbeat limit to 3200000 for its elaboration.
