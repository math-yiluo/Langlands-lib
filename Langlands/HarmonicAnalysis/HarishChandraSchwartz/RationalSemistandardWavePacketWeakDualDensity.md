# The orbit density through the dual round-trip fraction

This module expresses the Plancherel density at the class of an orbit
representative through the round trip of the two compact integrals on the
smooth dual of the conjugated inducing representation. This is the form of
the density needed for the pole data of Waldspurger, *La formule de Plancherel
pour les groupes p-adiques (d'après Harish-Chandra)*, VI.4.1(ii), printed
pp. 312–313 (`waldspurger-2003-plancherel`). There `µ` is a constant times
`j⁻¹`, and the pole orders are read on the operators of the round trip.

`componentDensity_eq_dualRoundTrip` fixes the comparison data `C`, a component
index `t`, an index `q` with a compact Weyl lift `n`, and a representative `A`
of a point in the orbit of `t`. Let `B` be the inducing object of `A`
conjugated by the point of `n`, a representation of the Levi of `χg`, and `B̌`
its smooth dual. Assume a special compact `L` equal to all compacts in the data
(`SourceCompactCompatibility`) and a generic cocharacter `ν`. Let `p₁`, `p₂` be
any continuations on their full domains of the compact integrals on `B̌` from
the opposite parabolic of the comparison data to the target parabolic and
back. Let `S` be the fraction extracted from the round trip `p₂ ∘ p₁` by any
compact vector `v` of the opposite picture and functional `ℓ` with `ℓ v = 1`.
Then `S ≠ 0`, `S⁻¹` is regular at every unitary parameter, and

```text
dens(class of A) = c_P · S⁻¹(1),
```

where `c_P` is the Plancherel density constant of `DensityScalar`.

The proof combines the following results:

- `componentDensity_eq_targetScalar` writes the density through the inverse
  canonical scalar `Ps.scalar⁻¹` of the target cocharacter. Here `Ps` comes
  from `OppositeScalarData.nonempty_pullback`, and the regularity of
  `Ps.scalar⁻¹` comes with it.
- `exists_normalizedOppositeToTarget` gives scalar inverse data and a nonempty
  open part of the generic locus. `ActualCommonLeviDualScalarRegion.exists_dualScalarRegion`
  turns them into a nonempty open set where `p₁`, `p₂` are regular and both
  round trips are the same scalar.
- `DynamicCommonLeviPairRoundTripFraction.exists_scalar_eq_transport_inversion`
  writes `Ps.scalar = Φ (ι f)`. Here `f` is the fraction of the round trip on
  the target picture. `DynamicCommonLeviPairPoleData.continuedCompositeRationalScalar_swap`
  identifies `f` with `S`.
- `inv_unitaryRegular_of_transport_inversion` transfers nonvanishing,
  regularity and the value at the trivial character.

The special compact supplies the two Levi-projection stabilities, as in
`RationalSemistandardWavePacketWeakRoundTripScalar`.

## Pole data on the smooth dual

`exists_dualScalarContinuations` gives, for a representative, full-domain
continuations `p₁`, `p₂` on the smooth dual `B̌`. It also gives nonempty open
subsets of their convergence domains, namely the regions of the continued
pairs of the normalized comparison. Finally it gives a nonempty open set `E` of
common regular parameters on which both round trips are one scalar. The
continuations come from `pairFullDomain_continuation`. The set `E` comes from
`ActualCommonLeviDualScalarRegion.exists_dualScalarRegion`, applied to the
scalar inverse data and the open part of the generic locus supplied by
`exists_normalizedOppositeToTarget`.

`exists_dualPoleData` takes such data and returns:

- a normalized coefficient `(v, ℓ)` on the compact picture of the opposite
  parabolic;
- unitary pole presentations of `p₁` and `p₂`;
- one product `Q` of unitary basis-coordinate roots clearing both;
- a presentation `n / d` of `S⁻¹`, where `S` is the fraction extracted from
  `p₂ ∘ p₁` by `(v, ℓ)`. Here `d` is free of unitary zeros and `Q² ∣ n`;
- a constant `c ≥ 0` with `|Q|² |d| ≤ c |n|` at every unitary parameter.

It also gives regularity of `S⁻¹` at every unitary parameter and
`dens(class of A) = c_P · S⁻¹(1)`.

The proof constructs the following data:

- the invariant form on the smooth dual (`HarishChandraSchwartz.dualInvariantForm`
  of `squareIntegrableCentralSubgroupForm`);
- normalized coefficients on both compact pictures, from
  `exists_compactPictureDualPairing_ne_zero` at a nonzero vector of the
  irreducible representative;
- the trivial intersection of the two radicals and the reciprocity of their
  modular characters (`DynamicCommonLeviPairDual.pairHaarReciprocity`);
- the two Levi-projection stabilities of the special compact.

It then applies `componentDensity_eq_dualRoundTrip` and
`DynamicCommonLeviPairPoleData.exists_pairPoleData`.

## Pole data with a given product

`exists_dualPoleData_of_sqBound` takes the same data as `exists_dualPoleData`
together with a regular function `Q` and a constant `C ≥ 0` such that
`|Q(y)|² ≤ C |S⁻¹(y)|` at every unitary parameter `y`, for the fraction `S`
extracted from `p₂ ∘ p₁` by every normalized coefficient `(v, ℓ)` for which
`S⁻¹` is regular at the unitary parameters. It returns unitary pole
presentations of `p₁` and `p₂` and polynomial operators `N₁`, `N₂` with

```text
U₁ · Q · (numerator of pres₁) = (denominator of pres₁) · N₁,
U₂ · Q · (numerator of pres₂) = (denominator of pres₂) · N₂,
```

where `U₁`, `U₂` are the remainders of the two pole factorizations. The proof
builds the same normalized coefficients and invariant form as
`exists_dualPoleData`. It obtains the regularity of `S⁻¹` from
`componentDensity_eq_dualRoundTrip` and applies
`DynamicCommonLeviPairPoleData.exists_pairPoleData_of_sqBound`.
