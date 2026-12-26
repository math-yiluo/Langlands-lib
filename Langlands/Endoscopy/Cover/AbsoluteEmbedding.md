# Pinned torus embeddings over the absolute Galois group

`AbsoluteEmbeddingStatement` gives the torus maps used in the comparison
of sections at the end of the proof of Proposition 4.5.1 in Kaletha,
*Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
pp. 67–68. It treats the Weil pullbacks of the absolute Galois labels.
The formula with a second label is a change of coordinates that allows the
same construction to be used after insertion of the endoscopic correction.

Let $T$ be a torus over $F$, with separable closure $K$. On its geometric
lattices take a reduced based pairing with compatible Galois action, and
write $t$ for a label satisfying `HasTitsLabel`. Fix a continuous map of
topological groups $q:W\to\operatorname{Gal}(K/F)$. In a matrix L-group fix
a dual splitting with locally constant section $s$ and normalized simple
Tits representatives satisfying the braid relations. Suppose $m$ is a
pinned lift of the relative Weyl elements. Let $B$ be an ambient matrix
subgroup over $W$ containing the L-group. Assume the dual torus map
$J:z\mapsto (j(z),1)$ into $B$ is continuous in the analytic topology.

Then $m$ is locally constant and is the unique pinned lift. There is a
unique continuous injective homomorphism from `weilPullback t q` to $B$
over $W$ restricting to $J$ with section matrix $m(w)s(w)$. For every
additional label $t_x$ with parameter cochain $u_0$, there is also a
unique such homomorphism for $t t_x$ with section matrix
$$
j(u_0(w)^{-1})\,m(w)s(w).
$$
Indeed the cochain convention is
$u_0(vw)=u_0(v)\,{}^v u_0(w)\,t_x(qv,qw)$, so dividing the torus
coordinate by $u_0$ removes the extra label. Both assertions fix the
section, with no quotient by conjugacy. Identifying $u_0$ with a parameter
from a z-pair is a separate issue.
