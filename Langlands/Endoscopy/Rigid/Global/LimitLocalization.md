# Localization on finite representatives of a global cocharacter class

This module realizes the maps $l_v$ of Kaletha, *Global rigid inner forms*,
§3.7, Lemma 3.7.2 (pp. 45–46) in the absolute orbit model.
`GlobalPlusTor` is the torsion group of `DivisorDescent` in absolute
positions. `cocharacterLocalization` is the restriction to this group of
the normalized orbit sum at the distinguished point above $v$.
Its target is torsion in the larger coefficient group modulo the
augmentation of the inner group by the decomposition image at $v$.

Let $v$ belong to the finite set of a level splitting the coefficients.
The finite stabilizer and the absolute decomposition image give the same
augmentation submodule. For one inclusion apply the lift's compatibility
with the action on coefficients. For the other, every element of the
decomposition image fixes the finite distinguished point.
`Index.localEquiv` therefore acts by the identity on representatives.

`PlaceSystem.IsLift.localize_at` expresses the localization square using
such an equality of submodules. It follows from `localize_transition` by
checking the identification on quotient representatives. Restricting to
torsion gives `Index.cocharacterLocalization_toAbsolute`. Composing with
`Tower.Admissible.limitEquiv_of` shows that localization of a direct limit
representative is computed by the finite orbit sum. The transporters in
that sum move each position over $v$ to its distinguished point and use
the identity there. Their independence follows from `localize_eq` and
`PlaceSystem.separated`.

If $v$ lies outside the finite set, each position in the image misses
the orbit over $v$. The formula on single-position divisors gives zero
term by term. Thus on any admissible splitting tower the localizations
of each global class have finite support, by descent to one stage.
