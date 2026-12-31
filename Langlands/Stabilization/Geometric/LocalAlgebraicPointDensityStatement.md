# Algebraic points in an analytic open set

`Langlands.Stabilization.Geometric.LocalAlgebraicPointDensityStatement`
concerns a number field $F$ in universe zero, an arbitrary place $v$ and
the completion $K = \texttt{AtPlace}\ F\ v$. Let $X$ be an affine scheme
smooth over $F$. Equip the set of $K$-points `RingPoint F X K` with the
topology of evaluation on the global sections of $X$, as in
`PointTopology.AffineScheme`.

For **each** `ClosureMap F K` with embedding $i:\overline F\to\overline K$,
every nonempty open $W\subseteq X(K)$ contains a point $x$ such that there
is a point $y\in X(\overline F)$ satisfying

$$
x\circ\operatorname{Spec}(K\hookrightarrow\overline K)
= y\circ\operatorname{Spec}(i).
$$

Here `barSpec F` is the spectrum of the chosen algebraic closure over $F$.
Both sides of the equality are morphisms from the spectrum of the algebraic
closure of $K$ to the underlying scheme of $X$. The comparison uses the
specified `c.embed.left`. In particular the approximating point need only
be algebraic over $F$. The open-set formulation says exactly that such
points are dense, including when $X(K)$ is empty.

This is an internal local approximation statement for choosing algebraic
points subject to open conditions, for instance on smooth affine torsors.
Its mathematical basis is the local standard étale presentation of smooth
algebras (`Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`),
openness on complete-field points
(`isOpenMap_completeFieldCoefficientSmoothPointMap`), and density of
$F$ in each completion. A rational coordinate tuple in the open image
has an étale fibre finite over $F$. Its local lifts have algebraic
coordinates, whose minimal polynomials split over the specified copy of
$\overline F$. This file states the result.
