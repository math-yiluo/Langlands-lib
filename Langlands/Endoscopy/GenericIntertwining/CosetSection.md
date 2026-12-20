# Continuous representatives for open coset projections

The product of Weyl integrals in AGIKMS v3, §§1.7 and 2.3, uses quotient
coordinates. To construct compatible representatives for a pair of lifts,
the first set of representatives may have to lie in a proper subgroup of
the middle radical. This module proves an auxiliary topological result
for that purpose.

Let $q:G\to X$ be a continuous open surjection such that $q(g)=q(h)$
implies $q(gk)=q(hk)$ for every $k$. This is `CosetProjection q`.
Suppose $G$ is a first-countable locally compact nonarchimedean group
and $X$ is Hausdorff. For each open subgroup $K$ of $G$,
`CosetProjection.exists_section` gives a continuous section $s$ with
$s(q(K))\subset K$.

For an open subgroup $U$, choose approximate representatives $f(x)$ so
that $f(x)U$ meets the fiber of $x$, with $f(q(gk))=f(q(g))$ for $k\in U$.
Begin at $K$ with the extra requirement $f(x)=1$ on $q(K)$. To refine
from $U$ to $V\subseteq U$, choose a new center in $f(x)U$ whose
$V$-coset still meets the fiber. The predicate defining the choices is
unchanged under right translations by $V$, so the chosen center is
constant on the corresponding images of cosets.

Perform these refinements along a decreasing countable basis of compact
open subgroups inside $K$. Intersecting the nested closed parts of the
fiber inside these compact cosets gives a representative $s(x)$. On the
open set $q(s(x)U)$, all representatives lie in the same coset $s(x)U$
for each subgroup $U$ of the basis. This proves continuity.

`cosetProjection_restrict` treats the projection from a σ-compact subgroup
$L$ to the left cosets $H\backslash G$ of a closed subgroup in a locally
compact topological group, assuming $L$ meets every coset. Inverse right
translation gives a continuous transitive action of $L$ on the Hausdorff
locally compact quotient. The open mapping theorem for the orbit map,
followed by inversion, proves openness of the restricted projection.
