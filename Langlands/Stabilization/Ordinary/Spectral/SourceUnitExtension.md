# Spherical extension on the projected test space

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
proof of Corollary 5.2, pp. 71–73, adjoins a place and multiplies by the
unramified unit. This module derives the geometric formula for that
operation directly on the projected discrete tests. It permits several
new places.

A `SphericalRefinement` consists of a refinement $L\to M$ of discrete
levels with the prescribed outside subgroups at both levels for a single
system of transfer levels. The finite places in $M.V\setminus L.V$ must
be good for the corresponding tests with the given central character.

`SphericalRefinement.geometric_enlarge` identifies the geometric image of
the enlarged test with `RealizedTests.enlarge` of the original image. In
each component insert the point at $M.V$ into the adeles by putting the
identity at the other places. Its outside unit for $M$ is one by the
unramified character condition. Now `RealizedLevels.units_mul_outside`
identifies the old outside factor with the product of the added local
units. Restricting the inserted point to $L.V$ recovers its old
coordinates. The comparison `Matches.mem_localDomain` gives the same
height condition in the two models, so extension by zero in the adelic
formula agrees with extension by zero in the geometric one. Finally
`DiscreteDomain.reindex` accounts for every component of the geometric
height domain. This proof applies to every test at $L$ without a lifting
hypothesis for transfer tensors.

For a geometric enlargement with a test equal to this product of units,
`isTensorExtension` applies `RealizedTests.enlarge_eq_tensor`.
`extendsRows` then gives the finite span of stable rows from
`SourceStableExtension`, assuming containment of the enlarged geometric
images in the new test space, regular products and regular normalization
at the enlarged level.
