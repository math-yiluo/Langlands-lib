# Haar measure in lifted compact product coordinates

`RealReductiveGroup.coverCompactProductVolume` pushes Lebesgue measure on a
closed ball forward along the ordered product of lifted compact one-parameter
subgroups for a Lie algebra basis. The lemma
`RealReductiveGroup.exists_coverCompactProductVolume_le` bounds this measure
for a sufficiently small positive radius by a finite multiple of Haar measure
on the covered maximal compact subgroup.

The proof pushes Haar measure to the linear realization of the maximal compact
subgroup and uses the positive continuous density of Haar measure in its
product-of-exponentials chart. The projected lifted coordinates agree with
these product coordinates. After shrinking the ball, the density has a
positive lower bound and the lifted coordinate image lies in a neighborhood
on which the covering map is an open embedding. The preimage of a projected
measurable set is covered by its translates under the finite kernel. Haar
invariance bounds the measure of that preimage by the kernel cardinality times
the measure of the original set.
