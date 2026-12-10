# Haar measures on the factors of a product

`HaarProductFactorsStatement` says that if the product of two measures on
locally compact groups is a left Haar measure, each factor measure is a left
Haar measure. The groups carry their Borel measurable structures, and the
second factor is second countable.

`haarProductFactors` starts with compact neighborhoods of the two identities.
Their product contains a nonempty open rectangle, so both neighborhoods have
positive mass. Applying finiteness of the product measure on compact
rectangles gives finiteness on compact sets in each factor.

Invariance under translating one coordinate of a rectangle gives invariance
of the corresponding measure after canceling the positive finite mass of the
fixed neighborhood in the other coordinate. Positivity on nonempty open sets
follows by taking their product with the interior of that same neighborhood.

This is a consequence of Mathlib's definitions of Haar and product measures
and its rectangle formula `Measure.prod_prod`. The proof obtains the
`SFinite` instance for the second measure from the nonzero product, using
Mathlib's definition of `Measure.prod`.
