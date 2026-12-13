# Specializing regular similitude orbital identities

At a regular parameter, the equality of the ordinary and twisted sums
is independent of the choices of normalized orbital data. Uniqueness
of Haar measure expresses any new reference measure as a positive
multiple of the old one. `similitudeRegularFibreNormalization` compares
the sums and preserves integrability. Both sums change by the same
nonzero factor.

`SimilitudeRegularFibreMeasures.matching_of_frequently` specializes a
matching equality valid at regular parameters arbitrarily close to a given
regular parameter. The constant neighbourhood supplied by
`similitudeRegularFibreLocalConstancy` intersects those parameters.
At such an intersection point the two sets of orbital data give the
same equality by the common scaling relation. The transported sums
there are the sums at the original parameter. Specializing the same
neighbourhood at its centre provides termwise integrability for every
normalized choice there.

`SimilitudeRegularFibreMeasures.matchingLocus` collects regular parameters where some normalized pair of sums agrees. Haar uniqueness makes this independent of choices.
