# Projection through normalized intertwining operators

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.4, pp. 329–332, uses a normalized intertwining operator
as the last map in the twisted action and in the change of model
following (4). `NormalizedEvaluationStatement` isolates a sufficient
analytic condition for compatibility with projection, including in
the decompositions (6) and (7). This is a derived lemma.

On complex vector spaces with fixed models, `RankOne.NormalizedValue r A a`
means that for every vector $x$ and algebraic linear functional $\ell$,
$r(z)\ell(A(z)x)$ tends to $\ell(ax)$ as $z$ approaches zero through
nonzero complex values. The multiplier $r$ includes the inverse of the
normalizing factor. No regularity of the separate factors at zero is required.

`RankOne.NormalizedPath p q a b` describes two finite products $a,b$ with
initial and final projections $p,q$. The empty products start and end with
the same projection. At a step from $q$ to $s$, the two raw families $A,B$
are weakly meromorphic on the plane in the sense of `RankOneOrders`.
For each $x$ there is a neighborhood on which $sA(z)x=B(z)qx$,
as in the first conclusion of `RankOneIntegralStatement`. Both factors
adjoined to the products are normalized values with a common multiplier
for this step. The spaces, projections and multiplier may change at each
step. The projections are arbitrary linear maps.

The conclusion is $q(ax)=b(px)$ for every $x$. The statement assumes the
factorizations, comparison on the convergence sets and normalized limits.
It does not construct the normalizing factors or assert their compatibility
for any particular group.
