# Rational fibres of a cylinder on affine jet space

`Langlands.AffineJet.cylinderFibres` proves `CylinderFibresStatement` from
`Langlands.AlgebraicGeometry.ArcImage` over any field $k$. It translates the
fibre description of `Langlands.AffineJet.jetFibre` into the `UnionOfPlanes`
form used for rational points of a jet locus.

Suppose `Realizes S Z` at level $N$. In `Realizes.point_mem_iff_mem_image`,
a jet $z$ whose rational point belongs to $Z$ lifts to an arc in $S$ by
extending its coefficients by zero. Indeed `truncate_lift` recovers $z$, so
the membership test in `Realizes` applies. Conversely, the same test puts
the jet of every arc in $S$ in the rational locus of $Z$.

For an output jet $y$, set $Y=\operatorname{lift}(y)$. Apply `jetFibre` to
$Y$ using $2e<N$, admissibility of $S$ at level $N-e$ and constant Jacobian
order $e$ on $S$. Since $Y$ truncates to $y$, the preceding identification
makes the desired rational fibre the union of `fibreComponent N f x` over
all $x\in S$ with $f(x)=Y$.

Take as witnesses for `UnionOfPlanes` the image of this finite set of exact
solutions under
\[
  x\longmapsto \bigl(\operatorname{truncate}_N x,\;\ker(D_x\bmod X^N)\bigr),
\]
where the reduced Jacobian is `jetLinearMap N (jacobianAt f x)`.
By `AffineSubspace.direction_mk'` the kernel is the direction of the
component. The dimension clause of `jetFibre` gives this direction dimension
$e$. By `AffineSubspace.mem_mk'` a jet lies in the component precisely when its difference from the displayed
base jet belongs to the kernel. This proves the required equivalence even
when components overlap. An empty exact fibre gives the empty union.
