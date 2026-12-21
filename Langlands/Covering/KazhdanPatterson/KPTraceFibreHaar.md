# Comparing Haar integrals through a common image

This internal construction is motivated by comparing integration over a
cover centre with integration over scalars through a power map. It avoids
choosing a continuous section of either map.

For homomorphisms $p:G\to L$ and $q:H\to L$, `kpTraceFibreProduct` is the
subgroup of pairs $(x,y)$ satisfying $p(x)=q(y)$. Suppose $G,H$ are second
countable locally compact Hausdorff groups, $L$ is a Hausdorff space with a
group structure, and both maps are continuous with finite kernels. Assume
$q(H)\subseteq p(G)$ and $S=p^{-1}(q(H))$ is open in $G$.

For given Borel Haar measures on $G,H$, `exists_kpTraceFibreScale` gives a
single $a>0$ such that $a\int_G f=\int_H g$ for all complex tests with $f$
continuous, zero off $S$, and $f(x)=g(y)$ on the fibre product. It also
proves $g$ continuous.

The fibre product is closed. Its two projections onto $S$ and $H$ are
continuous open surjections with finite kernel, hence proper. Continuity
of $g$ descends along the second projection. Pushing Haar measure forward
along each projection gives a positive multiple of the prescribed Haar
measure, using the restriction to $S$ on the first side. The ratio of the
two constants gives $a$ because the lifted tests coincide and extending
the first integral from $S$ to $G$ adds zero.
