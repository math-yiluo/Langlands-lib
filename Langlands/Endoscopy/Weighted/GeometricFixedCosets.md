# Equivariant descent of geometric fixed structures to exact cosets

This module combines the exact lifting theorem in `RestrictedFrobenius` with
`GeometricTruncation` and the orbit tables of `FrobeniusTruncation`.
Let $K$ be the full integral subgroup, $K^F$ its fixed part, and
$q:G/K^F\to G/K$ the projection. Fix a geometric cut with a twist $j$ and an
injective centralizer map $e$. For a truncation $W$ at the fixed level,
`Compatible` requires that the geometric cut on $q(x)$ be equivalent to the
conjunction of integrality and acceptance at $x$, for exact solutions $x$.

By `Twist.readEquiv`, a fixed structure is represented by a retained point $y$
and a principal element $r$ with $e(rj)F(y)=y$ in $G/K$. Applying `exact_lift`
to a representative of $y$ gives a unique $x\in G/K^F$ above it satisfying
$$
e(rj)F(g)=g \qquad (g\text{ representing } x).
$$
Compatibility makes this a point of $W$. Conversely a point of $W$ supplies
such an $r$ by its solution property. The equation of representatives descends
to the geometric quotient, where compatibility ensures retention. Injectivity
of $e$ determines $r$ uniquely from the exact equation. These two arguments
prove surjectivity and injectivity of `lift`.

For a principal element $a$, translation by $e(a)$ carries the exact equation
to the one with label $ar F(a)^{-1}$ by `fix_translate`. The projection $q$
commutes with translation, so uniqueness of the lift proves `lift_smul`.
Consequently `liftFunctor` preserves labels on arrows. It is faithful by this
label formula, full by equivariance and injectivity on points, and essentially
surjective by surjectivity on points. Composing the two equivalences and
inverting yields `fixedEquiv`. When the orbit table and its finite indexing
are available, `tableEquiv` expresses the same comparison with its source
written as the groupoid underlying the table's point fibres.
