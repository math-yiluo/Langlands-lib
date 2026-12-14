# Spherical matching for tuples of corner tests

For each finite place of the CM field above a rational prime, `splitTupleCorner`
pulls a rational spherical Hecke function back along the matrix chart and maps it
into the Haar corner. This is a ring homomorphism. The multiplicative map
`unitaryTupleCorner` forms the product over the completions, applies the given
spherical base change homomorphism and maps the result into the unitary corner.

`isMatchingAt_tuple` assumes the spherical fundamental lemma and unramifiedness
at the prime, with the indicated Haar invariance and level masses one. If the
local division functions over this prime are the split corner tests, their
regrouping matches the unitary corner test.

## Origin and proof

This is a consequence of `isMatchingAt_spherical`. The two evaluation lemmas
use `rationalCorner_apply` to remove the volume factors. On the division side,
`divisionPrimeProduct_eq` expresses the regrouped test as a product over CM
places. Casting the rational product to the complex numbers and using
`completionProjection_division` identifies each factor with evaluation in its
matrix chart. This gives exactly the spherical function to which the fundamental
lemma applies.
