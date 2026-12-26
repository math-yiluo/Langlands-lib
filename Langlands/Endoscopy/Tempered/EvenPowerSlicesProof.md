# Applying the even orthogonal frame on a square ray

`Langlands.Endoscopy.EvenOrthogonal.evenPowerSlices` proves
`EvenPowerSlicesStatement`. This is a differential and measure calculation
for the regular orbit comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

Take the frame $C$ of `evenPowerFrame`. Its strict derivative formula gives
the stated trace pairings. At a nilpotent $x$ with $x^{2m}\ne0$, the
centralizer description holds throughout a neighborhood of $x$, so in
particular it holds at $x$. The derivative there is surjective and its
kernel is the commutator range.

For the square ray with ratio $s^2$, apply `evenOrbit` with $s^{-1}$.
This gives a group element $g$ with $s^2\operatorname{Ad}(g)x=x$ for
each of the specified nilpotents. Apply `homogeneousRay` to the nonempty
row covering the fiber. It gives the scaled fibers, the changes of frame,
and the vanishing of the invariants at the nilpotents. The doubled sum of
the frame degrees is $2m(m+1)$, furnishing the determinant exponent in
`adjointSlices`.

Use the inclusions into matrices for the Lie algebra and the group. The
first is a topological embedding and the second a continuous injection.
Both spaces inherit total disconnectedness from the matrix entries. Finite
dimension gives completeness and local compactness for the Lie algebra,
and `evenAction` supplies local compactness of the group, continuity of
the action and compatibility with scalars. The action is matrix conjugation
and the supplied chart agrees with the matrix exponential. Thus
`adjointSlices` applies with the frame masses, orbit separation and
weight condition on incidences assumed in the statement.
