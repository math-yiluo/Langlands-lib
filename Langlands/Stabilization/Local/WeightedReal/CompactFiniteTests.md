# Compact-finite tests in the smooth test topology

Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§§2.7, 5.2 and 5.4, passes from the weighted characters on
$K$-finite functions to distributions on the full compact smooth test
space. Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. I, V.1.2, pp. 468–471, uses the full smooth test space in
the real case. `CompactFiniteTestsStatement` isolates the density and
extension argument for that passage. The required continuity on the
finite tests with the induced topology still needs an estimate for the
distribution in question.

Let $M$ be a Hausdorff second countable smooth real manifold without
boundary. Let a compact second countable Hausdorff group $K$ act on the
right on $M$, written $r_k(x)$ with $r_l(r_k(x))=r_{kl}(x)$. Assume that
$r_k(x)=a(x,j(k))$ with $a:M\times N\to M$ smooth and $j:K\to N$
continuous, for a finite dimensional smooth real manifold $N$. This permits
using the ambient group action without choosing a smooth structure on its
compact subgroup. For example, for a space with commuting smooth left and
right actions of $G$, take $K=K_0\times K_0$ for a compact subgroup $K_0$,
$N=G\times G$, $j$ the inclusion, and $r_{(k,l)}(x)=k^{-1}xl$.

The submodule `compactFiniteTests E r` consists of the $f\in D(M)$ for
which the functions $x\mapsto f(r_k(x))$ belong to a common finite
dimensional complex subspace of the space of functions on $M$. This is
finiteness on both sides in the example. Give $D(M)$ the topology
`testTopology E M` and the submodule its subspace topology.

For each $f\in D(M)$ the saturation $S=\{r_k(x):k\in K,\ x\in
\operatorname{supp} f\}$ of its closed support is compact. The statement
puts $f$ in the closure of the compact-finite tests supported in $S$.
It also asserts density of the submodule in $D(M)$ and existence and
uniqueness of a continuous complex linear extension to $D(M)$ of every
continuous complex linear form on the submodule.
