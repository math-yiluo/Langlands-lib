# Rational parabolic point images and flags

Let \(D\) be a rational realization over a nonarchimedean local field,
and let \(B\) be a family as in `StandardFlagModels` with stabilizers
\(P_i\). For any set of indices \(s\), `B.stabilizer s` is the intersection
of the corresponding subgroups. `B.parabolic_iff` identifies the rational
parabolic point images with precisely the conjugates of these intersections.
The empty intersection is the whole group. `B.maximal_iff` identifies the
maximal proper members with precisely the conjugates of individual \(P_i\).
All conjugations are by elements of the concrete group.

## Intersections

Write \(a_i\) for the simple root omitted by the face of \(P_i\).
The standard parabolic of a subset \(I\) is the intersection over those
\(i\) with \(a_i\notin I\). Monotonicity gives one inclusion. For the
other, take the least face of a point in that intersection. No \(a_i\)
outside \(I\) can belong to this face. The missing roots exhaust the simple
roots, so the point belongs to the standard parabolic of \(I\). Conversely,
given \(s\), take all simple roots whose corresponding index lies outside
\(s\). Transport along the chart and rational conjugation gives the result
for all point images.

## Maximality on points

Suppose a rational parabolic point image contains the standard point
parabolic of \(I\). Represent the smaller group by its dynamic inclusion.
Its source is smooth, affine and connected, and the larger inclusion is
closed. `SubgroupFunctor.range_le_of_localField_points` lifts containment
on points to containment of subgroup functors. The larger functor therefore
contains the minimal standard one. The classification of standard parabolics
and their order show that it is standard for some \(J\supseteq I\).

If \(I\) is a coatom and its point subgroup is proper, no strictly larger
proper point image can occur. Conjugating the argument gives
`StandardModel.maximal`. Conversely, every maximal proper point image is
a rational conjugate of a standard point parabolic. Enlarge its root subset
to a coatom. The resulting point image is still proper by separation, so
maximality forces equality. The classification of coatoms by the given
indices completes the proof.
