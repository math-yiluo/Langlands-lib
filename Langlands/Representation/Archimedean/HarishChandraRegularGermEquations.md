# Central equations on the regular locus

`HasRegularEigenfunctionGerms` specifies the local test representatives
of a function on the regular locus. Near each regular point the test
agrees with the function and is invariant under conjugation between
points in a neighborhood. Its right central derivatives at the point
are the corresponding scalars times its value.

An invariant distribution with specified central scalars has a smooth
Haar representative for tests supported on the regular set.
`exists_smoothHaarRepresentative` constructs the function by gluing
local densities. Haar invariance under conjugation gives equality of
the test pairings on the open overlap of the regular locus with its
conjugate preimage. Smooth tests with support on that overlap and
continuity identify the values there.

The local cutoffs in `HarishChandraRegularEigenfunction` give compact
smooth tests agreeing with the representative. Left central derivatives
preserve the support condition for tests. The distribution equation
and central test transposition determine the right central derivatives
of the cutoff. This uses the local density and transposition arguments
of `HarishChandraRegularHaarDensity`, `HarishChandraRegularTraceRestriction`,
and `HarishChandraRegularEigenfunction`.
