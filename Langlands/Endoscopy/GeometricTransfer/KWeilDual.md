# Dual tori for a real character presentation

This module develops the locally constant part of the Weil side of the joint pairing used in Mœglin–Waldspurger I.2.3. It gives a coordinate calculation for the real case relevant to I.4.13. Write $M$ for the source character group of the presentation and $N$ for its group of relations. For a lattice $M$, the complex points of the dual torus are $\operatorname{Hom}(\operatorname{Hom}(M,\mathbb Z),\mathbb C^\times)$. `ComplexDual` uses this formula for any commutative group. The differential of `Presentation.weilDual` comes from $N\hookrightarrow M$. The real Weil group acts via the given involutions on cocharacters.

`minusOne` evaluates a cocharacter at $-1$. It sends a cocharacter and its negative to the same point, so the inverse in the twisted character action disappears on evaluation. This proves equivariance separately on both components of the Weil group. Naturality for the inclusion gives `halfMap`, a map of complexes from the twisted character model.

Write $(c,d)$ for a cycle in `weilDual` and $j$ for the standard lift of conjugation. The cocycle identity implies $c(1)=1$. Since $c$ is locally constant and $\mathbb C^\times$ is connected, $c(j^2)=c(-1)=1$. Applying the cocycle identity at $(j,j)$ and evaluating at an integral form $h$ on $N$ gives
$$c(j)(h)c(j)(h\circ\tau_N)=1.$$
The degree-one compatibility evaluated on an integral form $k$ on $M$ gives
$$c(j)(k|_N)=d(k)^{-1}d(k\circ\tau_M).$$
These identities are `weil_norm` and `weil_differential`. Local constancy of $c$ is essential to the argument for the first identity. The module does not treat arbitrary continuous Weil cochains.
