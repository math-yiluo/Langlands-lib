# The derivative of the framed Lie vector

`Langlands.Ngo.Local.DiscBracketDerivativeStatement` gives an algebraic
criterion for the bracket condition on a flag direction. It is derived
from the differential of the adjoint action for use in the dimension
problem of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.7,
pp. 46–47.

Let $G$ be split pinned over a field $k$, with finite Lie coordinates
$C$ and positive unipotent subgroup $U$. Let $i:A\to E$ and $r:A\to L$
be maps from a commutative $k$-algebra to extension fields. Equip each
of $A,E,L$ with a $k$-algebra section $d$ of the projection from its dual
numbers, compatible with both maps. Write $d(t)=t+\epsilon\partial t$
and apply $\partial$ to Lie vectors in coordinates $C$.

Take a Lie vector $Y$ over $A$ and set $Z=i(Y)$. Suppose a frame
$j\in G(E)$ has $d(j)=j(1+\epsilon v)$, using the tangent kernel
identification for $v\in\mathfrak g(E)$. Assume
$$
\partial(\operatorname{Ad}(j)Z)=0,\qquad
r(Y)-a\in\mathfrak u(L),\qquad \partial a=0
$$
for some $a\in\mathfrak g(L)$. Then there is a Lie vector $w$ over $A$
with $w=\partial Y$, $[Z,v]=i(w)$ and $r(w)\in\mathfrak u(L)$.
The intended application uses the disc, a field above its generic point
and its residue field. The maps in the statement need no injectivity or
surjectivity hypotheses.
