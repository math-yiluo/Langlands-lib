# Finiteness from stabilizer masses

Let $D$ be a finite-dimensional simple rational algebra with involution $\theta$.
Assume every nonzero element is a unit and the entries of the finite diagonal
block $c$ are symmetric units. Extend this block by a hyperbolic plane. Write
$G$ for the product of the real and finite adelic isometry groups and $\mu$
for Haar measure on $G$.

`planeVolume_finite_of_stabilizers` assumes an `IsOrbitProduct` formula for
each rational symmetric value, including zero. Its two factors are Haar
measure on the vector stabilizer and an s-finite measure on the adelic space
which is finite on compact sets. Assume also that the rational stabilizer
has a fundamental domain of finite mass in each such stabilizer. Then the
punctured theta measure is finite on compact sets and the ambient domain
`planeIsometryDomain` has finite $\mu$-mass.

The argument combines the unfolding in `HermitianPlaneUnfolding` with the
compact intersection result in `HermitianPlaneHaar`. For a compact set $C$,
`planeCompactLevels` takes the rational values lying in both images of its
projections under the corresponding Hermitian value maps `planeValueOver`.
Continuity makes these images compact, so `finite_rational_levels` gives a
finite set. The projection of each orbit has constant level. Thus only this
finite set can contribute to `planeThetaMeasure_eq_sum` on $C$. By
`planeProjection_map_restrict` each contribution is the stabilizer mass
times the measure of $C$ for that orbit.

Finally `exists_compact_plane_hits` gives one compact set containing a
nonzero transformed rational vector for every element of $G$. The sets
of group elements giving a hit at a specified vector cover the domain.
Countable subadditivity and the counting measure formula for the theta
measure bound the domain mass by the theta measure of that compact set.
