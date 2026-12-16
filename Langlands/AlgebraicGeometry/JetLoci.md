# Linear conditions and polynomial images in finite jet spaces

This module states finite-dimensional geometric results for the affine jet
schemes `Langlands.AffineJet.space`. The motivating examples come from
Goresky, Kottwitz and MacPherson, *Codimensions of root valuation strata*,
Proposition 6.0.1 (pp. 14–15), Theorem 8.2.2 (p. 19), Lemma 10.5.1
(pp. 23–24) and formula (12.0.6) (p. 31 of the supplied preprint).
The statements isolate the linear and fibre dimension arguments in a form
independent of the root system.

## Linear conditions

Write $V=k^{J\times\mathrm{Fin}(N)}$ for the space of coefficient tuples.
For a linear form $a$ on $V$, `linearPolynomial` uses the coefficients
$a(e_l)$ on the coordinate vectors. The set `linearCut a b` consists of
prime ideals containing the polynomials for every $a_i$ and avoiding those
for every $b_j$.

`LinearCutStatement` identifies this test on rational tuples with the given
linear equations and inequations. It gives the coordinate sums for the same
test over any extension field. With `J` and the family of inequations finite,
the locus is locally closed. If nonempty as a scheme locus it is irreducible
and its codimension equals
\[
  |J|N-\dim_k\bigcap_i\ker a_i.
\]
Indeed the equations define a linear subspace, and the nonvanishing conditions
cut out an open subset in it. No algebraic closure hypothesis is needed here.

## Polynomial images

`jetMorphism N f` is the scheme endomorphism induced by the polynomials in
`jetPolynomials N f`, for a tuple `f` of polynomials with power series
coefficients. `JetImagePointsStatement` concerns finite `J`. It states that
the map on points represented by tuples over an extension $K$ agrees with
`evalJet` after mapping the coefficients to $K$. If $K$ is algebraically
closed, a tuple $y$ represents a point in the set-theoretic image of a
locally closed locus precisely when some tuple over $K$ in that locus maps
to $y$. The reverse passage from scheme points to tuples uses the existence
of a rational point in a nonempty finite type fibre over $K$.

`UnionOfPlanes e S` expresses a finite union of translates of linear
subspaces of dimension $e$. It allows the empty union and imposes no
disjointness. `JetImageCodimensionStatement` concerns finite `J` over an
algebraically closed field. For a locally closed irreducible source locus
$Z$, assume that every rational fibre in $Z$ is such a union. The statement
asserts constructibility and irreducibility of the image, and
\[
  \operatorname{codim}(f_N(Z))=\operatorname{codim}(Z)+e.
\]
Here codimension uses all the scheme points of the indicated subsets. The
dimension calculation comes from the fibre dimension theorem. The nonempty
closed fibres have dimension $e$, and the two ambient affine spaces have
equal dimension. For root valuation strata this uses the shape of the fibres
in (12.0.6) to recover the numerical contribution computed by tangent spaces
in §11.2, p. 30. Local closedness of the image in Theorem 8.2.2 requires a
separate argument.
