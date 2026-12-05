# The canonical scalar as an inverted dual round-trip fraction

This module restates the scalar identity of
`DynamicCommonLeviPairRoundTripValue` as an identity in the function field. The
statement follows the identification after equation (10) of Waldspurger, *La
formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
VI.4.1(ii), printed p. 313 (`waldspurger-2003-plancherel`). There the
Plancherel density is a constant times the inverse of the round-trip scalar
`j`.

## Regularity and value of an inverted transported fraction

`inv_unitaryRegular_of_transport_inversion` is generic. Let `e : H ≅ G` be an
isomorphism of connected reductive group schemes. Let `Φ e` be the induced
isomorphism of function fields (`rationalUnramifiedFunctionFieldEquiv`) and `ι`
inversion of the parameter on the function field of `H`. Let `P = Φ e (ι S)`
with `P ≠ 0` and `P⁻¹` regular at every unitary character of `G`. Then
`S ≠ 0`, `S⁻¹` is regular at every unitary character of `H`, and the two
inverses have the same value at the trivial character. Regularity is
transferred pointwise by `rationalFunctionRegularAt_equiv_iff` at the unitary
character `rationalUnitaryUnramifiedCharacterRestrict e.inv y`, followed by
`RationalFunctionUnitaryRegular.inversion` and the involutivity of `ι`. The
values agree by `rationalUnitaryValue_functionFieldEquiv_one` and
`rationalUnitaryValue_inversion`.

## The canonical scalar

The setting is that of `DynamicCommonLeviPairRoundTripValue`. `χ` has literal
Levi `M(F)`. The cocharacters `ψ`, `ψ'` have the same centralizer and opposite
parabolics and radicals. `K` is in Iwasawa position for `P(ψ)`, `P(ψ)⁻` and
`P(ψ')` and is stable under the projections of `P(ψ)` and `P(ψ')` onto `M(F)`.
`X` is a representation of `M(F)` with normalization data `D`, which make it
irreducible and square integrable modulo a split central subgroup.

`exists_scalar_eq_transport_inversion`: let `Ps` be opposite scalar data for
`X` changed to `ψ`. Let `p₂` and `p₁` continue, on the smooth contragredient
and on their full domains, the compact integrals from `P(ψ)` to `P(ψ')` and
back. Then there are a compact vector `u` of the picture of `P(ψ)` and a
functional `ℓ` with `ℓ u = 1` such that the canonical scalar of `Ps` is
nonzero and

```text
Ps.scalar = Φ (ι f),
```

where `f` is the fraction extracted from the round trip `p₁ ∘ p₂` by `u` and
`ℓ`, `ι` inverts the parameter, and `Φ` transports along
`parameterChangeIso χ ψ hψ`.

The proof makes the same choices as the proof of
`DynamicCommonLeviPairRoundTripValue.unitaryValue_mul_roundTrip`:

- the invariant form from square integrability;
- full-domain continuations of the pair on `X`, from unitarizability;
- compact vectors `φ`, `φ'` with nonzero duality pairing, and `c` the inverse
  of that pairing.

It then takes `u = φ'` and `ℓ = c ⟨φ, ·⟩`.
`DynamicCommonLeviPairRoundTripValue.scalar_eq_transport_inversion` gives the
equality, and `DynamicCommonLeviPairRoundTripValue.scalar_ne_zero` gives
nonvanishing.
