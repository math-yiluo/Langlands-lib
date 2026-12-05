# Projected unitary restriction of the tensor realization

`JointAutomorphicFormsRealization.isSmoothVector_finite` deduces finite
adelic smoothness of a realized Hilbert-space vector from the open
stabilizer of its automorphic form. It pulls that stabilizer back through
the finite adelic group equivalence and uses injectivity of the realization
to transfer the fixing equation. If the Hilbert summand lies in the
scalar-character component, `JointAutomorphicFormsRealization.toFiniteScalar`
then places each realized vector in `ClozelFiniteScalarL2`.

`AutomorphicTensorFactors.projectedUnitaryMap` composes the tensor
isomorphism with this inclusion and the projected unitary restriction in
`ClozelFiniteScalarRestriction`. It uses that module's hypotheses on the
division datum, compact quotients, chart rank and unitary scalar character,
and lands in the specified closed irreducible unitary summand. The
finite adelic unitary group acts on the tensor product through its inclusion
on the finite factor. To check equivariance, the tensor and Hilbert-space
finite actions agree by injectivity of the realization, and the inclusion
of a finite adelic unitary point has trivial archimedean component.

If a vector in the Hilbert summand is finite for the specified compact
and finite adelic groups and has nonzero projected restriction,
`AutomorphicTensorFactors.projectedUnitaryMap_ne_zero` evaluates the map at
its inverse image under the tensor isomorphism.
`AutomorphicTensorFactors.exists_nonzero_finiteUnitaryIntertwiner` then
fixes an archimedean vector using the tensor slice in
`HarrisClozelSimilitudeLocalOccurrence` to obtain a nonzero intertwiner from
the finite factor.
