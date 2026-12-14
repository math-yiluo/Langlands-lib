# Uniform membership in finite product levels

`similitudeProductLevel` is the set in the finite adelic group defined by membership in the given open subgroup at every place. The two results apply to the level conditions in `SimilitudeTensorLevel` and `SimilitudeUnitOutside`.

If this product is open, a compact set of adelic points lies in the prescribed local levels outside a single finite set of places. Indeed, removing a finite truncation leaves a point tending to the identity by `AdelicGroupPoints.tendsto_truncate`. For each finite set the condition on the remaining components is open, because it is preserved by multiplication by points of the open product level. A finite subcover gives uniformity.

If the product is also compact, include it into the full adelic group with identity infinite component. Apply uniform membership to its images under the adelic automorphism and its inverse. Each element of a local level lifts by insertion at that place, so the two membership statements give both inclusions for invariance outside finitely many places.
