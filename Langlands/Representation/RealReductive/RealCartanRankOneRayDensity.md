# Removing the chart half-density from rank-one matching

`HasCartanRayNumerators` identifies the regular character multiplied by
$t=\sqrt{|q|}$ with the given numerators on the split ray for $q>0$ and
on the compact ray for $q<0$. These are local identities near $(z,q)=(0,0)$,
where $z$ ranges over the root kernel. There is no condition on the wall.

This is a consequence of the conjugation and matching results in
`RealCartanRankOneSliceClass` and `RealCartanRankOneGroupMatching`.
The two rays approach the zero normal vector with square-root speed.
To obtain smooth dependence in the signed variable $q$ we instead evaluate
the chart half-density at $(u,q/u,0)$ in the root coordinates, keeping
$u>0$ fixed and small. This section has quadratic invariant $q$. Applying
conjugation invariance of the weighted value to the constant class function
$1$ gives the same half-density on the punctured rays. A cutoff retains
this formula near the origin and gives a smooth function $m(z,q)$ positive
at the origin.

`eventually_rankOneWallDerivative_eq_of_casimir` assumes a Casimir
eigendistribution, a smooth regular Haar representative invariant under
conjugation, and smooth extensions of both numerators. It applies weighted
matching to the extensions multiplied by $m(z,t^2)$ and $m(z,-t^2)$.
Each multiplier has zero first derivative in $t$ at zero, so cancellation
of $m(z,0)$ gives equality of the two first derivatives for all $z$ near zero.
