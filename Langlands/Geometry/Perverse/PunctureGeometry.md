# Choosing a closed coordinate on a relative affine line

The lemmas in `WeightAmplification.Puncture` let us choose a coordinate
on the affine line that avoids finitely many exceptional values, then
extend a condition on one fiber to a neighborhood in the base.

For a finite field $k$, `avoid` finds a closed point $d$ of $\mathbf A^1_k$
outside a given finite set of points, with $|\kappa(d)|>2$. The proof
excludes the closed members of the set and all points of degree at most
one. These form a finite set, so their complement contains a dense open.
The Jacobson property gives a closed point in this open. Its residue
field has cardinality $|k|^{\deg(d)}$ with $\deg(d)\geq 2$.

For an irreducible scheme $S$ and a nonempty open $W$ in $\mathbf A^1_S$,
`finite_bad` shows that only finitely many points over the generic point
of $S$ lie outside $W$. This is the one-coordinate case of
`finite_setOf_over_genericPoint`, where the coordinate reindexing acts
as the identity.

Suppose $r:D\to S$ and $b:D\to\mathbf A^1_k$ exhibit $D$ as the product
over $k$. Fix a point $d$ of the line with finite residue field and an
open $W\subseteq D$. If all points over both $s\in S$ and $d$ lie in
$W$, `shrink` finds an open neighborhood $V$ of $s$ such that
$r^{-1}(V)\cap b^{-1}(\{d\})\subseteq W$. Indeed,
$D\times_{\mathbf A^1_k}\operatorname{Spec}\kappa(d)\to S$ is finite
by base change. The preimage of $D\setminus W$ therefore has closed
image in $S$. This image misses $s$, and its complement works because
every point of $D$ with coordinate $d$ lifts to the fiber product.
