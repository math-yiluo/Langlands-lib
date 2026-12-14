# Two distinguished stabilizer masses

Work over a finite dimensional simple rational algebra in which every nonzero
element is a unit. Let the involution be of the second kind and let the
coefficient $a$ be a symmetric unit. Use a normalized family of fiber measures
as in `HermitianNormalizedFibers`.

`HasReducedFrameTests` packages the group and the transformation laws in
`IsFrameTestOrbit` together with the cover used by `IsFrameUnfolding.masses_eq`.
For every positive dilation followed by a real modulation, multiplication by a
word in the rational generators reduces the parameter to a dilation by at
least one times a member of one fixed compact set. The test family and the
cover concern the same group. This is a hypothesis on the tests for a chosen
lattice and basis.

`IsNormalizedFrameFamily.distinguished_masses` assumes this reduction for a
lattice containing one, a finite ambient domain of mass $v$, and finite
stabilizer covolumes away from $0$ and $a$. If the normalized orbit rectangles
at $0$ and $a$ have stabilizer masses $m_0$ and $m_1$, respectively, then
both equal the real value of $v$.

This is a consequence of two comparisons. `IsNormalizedFrameFamily.exists_unfolding`
extends the two given masses to all levels while unfolding with the restriction
of ambient Haar measure to `frameUnitaryDomain`. Discreteness and
`HasFiniteDomainMass.mass` give this restriction total mass $v$. It is finite,
so `IsFrameUnfolding.masses_eq` applies to the extended masses. Substitution
at the two specified levels gives the result without evaluating $v$.
