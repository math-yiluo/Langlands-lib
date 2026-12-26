# Common root measures in the two wall charts

`RootBases.rootVolume` uses the target label to transport the common
root bases, restricts them to the inversion space of a lift $w$, and
pushes forward the scaled coordinate volume by `expDomain`. At a ratio
of two labels this recovers `RootBases.quotient` by definition. The
separate target argument also permits using the inverse lift directly.

Suppose $w$ is represented by one and the source and target refine a
common parabolic by opposite inner parabolics. Write $T$ for the target
inner parabolic and $d$ for the real dimension of the inversion space.
`wallVolume` gives the inner nilradical subgroup the measure $r^d$ times
`expVolume` for `RootBases.wallBasis`. It is Haar for nonzero $r$.

`wallVolume_forward` identifies its quotient with `rootVolume`.
For source and target labels represented by one and Cartan-paired bases,
`wallVolume_backward` does the same for the reverse measure and the
inverse lift. Both proofs use `Wall.Refines.quotient_expVolume` and
`RootBases.addHaar_eq_of_subset`. Equality of dimensions follows from
the equivalence of basis index sets. In the reverse case
`Wall.Refines.reverse_expVolume` first transports the volume by Cartan,
and `wallBasis_backward` identifies its basis vectors up to reordering.

Given an evaluation vector spanning the inner split direction,
`wallCoordinates` obtains the measured opposite chart for these two
root volumes. `normalize_of_tests` applies `WeylLift.LineTests.normalize`
when the evaluation vector is nonzero and trace-dual to a form spanning
the inversions, the inducing representation is unitary and admissible,
and the unnormalized line tests hold for the given graded spectrum.
The assertion is conditional on these tests. The two volume identities
remove the need to assume a comparison of measures separately.
