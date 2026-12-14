# Twisting Frobenius by a prime-local matrix

`virtualMatrixTwist` proves `VirtualMatrixTwistStatement`. Apply
`virtualPowerCoordinates` to a power of the given abelian scheme and specialize
the additive functor twice, to the prime-local and rational categories.
Both sets of coordinates use the same integral inclusions and projections.

Apply the scalar map entrywise to the invertible matrix and transport the
result back through the prime-local coordinates. This gives a unit `u` because
both maps preserve multiplication and identity. The comparison to rational
morphisms preserves composition, inclusions and projections, so it acts
entrywise. On each scalar entry it is the inclusion into the rationals.
Finally, in computing the entries of `u` composed with Frobenius, naturality
moves Frobenius through each inclusion. This gives the indicated scalar
multiples of Frobenius on the original scheme.
