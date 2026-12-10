# The point count at a normal tame refinement

`cmHarrisTameHeckePointCount` is the fixed-point sum for the intersection
correspondence of a tame double coset, divided by the nonzero scalar in its
point-count coefficient map.

`cmHarrisPointCountHeckeConjugateRefinementSum_eq` relates this normalized count
to the place-model fixed-point sum on the conjugate normal refinement. For a
finite fixed-point set on that refinement, the latter sum is the normalized
count times the transport scalar and the index of the normal refinement in
the intersection.

The proof uses the finite geometric torsor over the intersection to obtain
the index by `cmIntegralTameHeckeFixedPointSum_refinement`. Converting the
unrefined model sum to `traitFixedPointSum` makes
`traitFixedPointSum_conjugatePlace` applicable. Dividing and multiplying by
the transport scalar recovers the unnormalized count.
