# Volume after replacing the fibers of a lattice

`Langlands.Endoscopy.Tempered.LatticeFiberVolumeStatement` is a derived
Haar measure calculation for the regular nilpotent comparison in
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. The intended subgroup direction is the Lie centralizer.

Let $Y,B$ be locally compact second countable abelian topological groups
with Borel sets and additive Haar measures $\mu,\nu$. Suppose the
continuous additive maps $C:B\to Y$ and $R:Y\to B$ satisfy $RC=1$.
For compact open subgroups $L\subseteq Y$ and $T\subseteq B$ put
$$
 A=(L+C(B))\cap R^{-1}T,\qquad K=C^{-1}L.
$$
The subgroup $A$, defined as `latticeWithFiber C R L T`, is compact and
open, and
$$
 \mu(A)\nu(K)=\mu(L)\nu(T).
$$
The two subgroups $A$ and $L$ project to the same subgroup modulo $C(B)$.
Their nonempty fibers have volumes $\nu(T)$ and $\nu(K)$ in the
$R$-coordinate. This permits replacing a lattice by one adapted to the
splitting, even when its fibers in these coordinates are translated.
