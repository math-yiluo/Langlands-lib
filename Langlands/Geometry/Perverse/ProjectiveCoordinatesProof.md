# The coordinate argument on projective charts

`projectiveCoordinates` proves `ProjectiveCoordinatesStatement`. It adapts
the coordinate argument of Deligne, *La conjecture de Weil. II*, Publ.
Math. IHÉS 52 (1980), §6.1.7, p. 244, to a finite standard open cover.

Let $S$ be irreducible and $N$ finite. Fix a coordinate $r\in N$ and let $L=\mathbf A^1_S$. Over $L$ the affine
space with coordinates indexed by $N$ is isomorphic to the affine space
with the other coordinates indexed by $N\setminus\{r\}$, where the
structure map on the first space is projection to coordinate $r$.
`coordinateChart` constructs the forward map by keeping the other
coordinates, and the inverse by inserting the pullback of the coordinate
on $L$. The two composites are identities by the universal property of
affine space, checked on the base and on all coordinate functions.
The second space identifies with the standard open at $r$ in
$\mathbf P(N;L)$, giving the required open immersion.

On each standard chart of $\mathbf P(N;S)$, choose the nonempty opens
avoided by the coordinates of $E$. The affine result
`AlgebraicGeometry.finite_setOf_over_genericPoint` in
`WeilConjectures.AlgebraicGeometry.GenericFiber.ProjectiveCoordinate`
gives a finite set containing the corresponding part of the generic
fibre. Its image in projective space is finite. The standard opens cover,
so $E\cap p^{-1}(\eta)$ lies in the union of finitely many such images,
where $p$ is the projection to $S$ and $\eta$ its generic point. Here
$E$ can be any subset. The conclusion concerns finiteness of a set of
points and requires no scheme structure on $E$.
