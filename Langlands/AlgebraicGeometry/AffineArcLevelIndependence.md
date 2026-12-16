# Independence of the level for locally closed affine cylinders

`Langlands.AffineJet.levelIndependence` proves `LevelIndependenceStatement`
from `Langlands.AlgebraicGeometry.AffineArc`. Let $k$ be algebraically closed
and $J$ finite. Suppose a locally closed locus $Z$ at a positive level $M$
realizes the set of arcs $S$. The proof uses `truncate_lift`,
`project_truncate` and `Admissible.mono` from `Langlands.Algebra.AffineJet.Truncation`
and the point and codimension comparisons in `Langlands.AffineJet.jetProjection`.

## Existence at an admissible level

For any $N$, send an $N$-jet to the $M$-jet of its lift with all higher
coefficients zero. On coordinate rings, the variable for coefficient $i<M$
maps to the corresponding variable if $i<N$ and to zero otherwise. On
constants and variables, this substitution followed by evaluation at an
$N$-jet agrees with evaluation at the resulting $M$-jet. The two ring maps
therefore have the same kernel, which identifies the image point.

The inverse image of $Z$ under this morphism is locally closed. Truncating
an arc at level $N$ and lifting it preserves its $N$-jet. When $S$ is
admissible at $N$, this also preserves membership in $S$. The rational
point test for $Z$ therefore gives exactly the test for the inverse image.

## Uniqueness and codimension

The jet scheme is Jacobson because its coordinate ring is a polynomial
ring in finitely many variables over a field. By the Nullstellensatz,
every closed point is the kernel of evaluation at a tuple over $k$. Every
such tuple is the truncation of its lift, so two realizations at level $N$
agree on all closed points. For a locally closed set $A$ and another one
$U\cap C$ with $U$ open and $C$ closed, failure of $A\subseteq U\cap C$
makes at least one of $A\cap U^c$ and $A\cap C^c$ nonempty. Each is
locally closed, so any nonempty one contains a closed point. This proves
both inclusions between the realizations.

For $M\le N$, admissibility passes from $M$ to $N$. Projection on rational
points takes the $N$-jet of an arc to its $M$-jet. Thus the inverse image of
$Z$ by projection realizes $S$ and is the unique such locus at $N$.
Comparing two levels in their natural order, the locus at the larger level
has the same scheme codimension as the one at the smaller level by the
projection formula for `schemeCodim`. All terms indexed by realizations in
`arcCodim` consequently have the value `schemeCodim Z`. The given positive
level and its realization supply a term attaining this infimum.
