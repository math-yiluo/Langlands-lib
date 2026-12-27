# Unramifiedness at infinity

Take a tuple of sections with the prescribed open conditions and its finite
toral lift. Let $q$ be a maximal ideal in the normalization of the second
chart of the cover. Assume that the prime on the quotient chart under $q$
belongs to the zero fibre of its parameter. This fibre is the one at
infinity in the coordinates of the first chart.

`FiniteLift.infinity_regular` proves that the reduction of the second
trivialization is regular for the ambient root datum. If the ambient Weyl
group order is invertible, `FiniteLift.infinity_inertia` proves that inertia
over the cover field is trivial. `FiniteLift.ramification_at_infinity`
gives index one over both the cover and the quotient chart.

## Proof

`normalizedReduction` reduces an integral additive evaluation in the
residue field of the normalization. If the product of the root values is
the image of an element outside the contracted prime, each root has nonzero
reduction. In the second trivialization from `DiagonalInfinityLift`, this
product is the ambient discriminant by `infinityVector_image`. It avoids
the contracted prime by `lowerDiscriminant_unit_on_fibre`, which uses the
open condition on the entire fibre at infinity.

`inertia_of_regular_reduction` applies to an injective Weyl action compatible
with the integral evaluations. Inertia fixes each evaluation modulo $q$.
The Weyl group order remains a unit in the residue field, so the regular
point has trivial stabilizer by `toralRegular_free`. Injectivity kills
inertia. Apply this argument with `coverWeyl` and `infinityVector_action`.
The ramification index over the cover equals the inertia order by
`chartRamificationIdx_eq_card`. The tower formula and index one for the
deck quotient give the assertion over the quotient chart.
