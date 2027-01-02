# Filling cycles by successive joins

This module gives an internal exactness criterion for the flag resolution. Let $\alpha$ be a nonempty join semilattice and $\delta$ a map preserving binary joins with $\delta x\le x$. Assume that for any $a,x$, eventually $\delta^i a\le x$ as $i$ increases. These are the fields of `Shrink`. Write `Near δ x y` for

$$
 \delta y\le x\le y.
$$

A flag must satisfy this relation for every ordered pair of its vertices. For a chain $c$ supported on weak flags with $dc=0$, take an upper bound $a$ of all vertices in its support. The maps $J_t(x)=x\vee t$ preserve the relation since $\delta$ preserves joins and decreases each element. Also, whenever $x$ is near $y$, the vertex $J_{\delta t}(x)$ is near $J_t(y)$. This includes the diagonal $x=y$.

`Shrink.fill_join` constructs a weak filling of $(J_{\delta^i a})_*c$ by induction on $i$. First $J_a$ sends all occurring vertices to $a$, so prefixing $a$ gives a filling by the cone identity. Given a filling $b$ for $(J_t)_*c$, subtract the prism of $c$ for the maps $J_{\delta t},J_t$. The mixed relation just proved makes its support valid, and the prism identity gives boundary $(J_{\delta t})_*c$ for the difference.

For `Shrink.exact` the union of the vertices in the support is finite, hence has a common upper bound $a$. A single iterate $\delta^i a$ lies below every vertex in this finite union, making the last join map the identity there. For a strict cycle, projecting the resulting filling by `regular` preserves its boundary by `On.d_regular` in `FlagPrism`. The empty vertex set causes no exception since the semilattice is nonempty. In particular, the argument includes the augmentation in length zero. The upper bound and iterate may depend on the cycle, which suffices for exactness.
