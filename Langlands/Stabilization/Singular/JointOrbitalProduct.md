# Signed orbital values for joint tests

This is a derived analytic step for Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3, pp. 392–393, equation (9.3.1). Fix a semisimple datum $r$ over a number field, with affine locally finite type group and right invariant adelic Haar measure. Use `OrbitMeasureSystem` $A$ for $r$, with an adelic point, compatible local and adelic measures, integral conjugacy and unit and box normalizations at level $S=A.S$.

For weights $\Delta_v(c)$ on ordinary local classes let `signedLocal` be
$$
 d_v(h)=\sum_c\Delta_v(c)e(c)O_c(h),
$$
using `placeClassSign` and `placeOrbitalValue`. The function `awayFactor` is one on $S$ and $d_v(1_{U_v})$ off $S$. Suppose for every adelic class $b$ the factors $\Delta_v(b_v)$ are one almost everywhere in the sense of all but finitely many places and have product $\omega_b(\kappa)$, for the given characters and parameter.

`JointOrbitalProductStatement` gives continuity and linearity of each $d_v$ at fixed compact support, finite multiplicative support of `awayFactor`, and existence of a product functional $W$ for the family $(d_v)_{v\in S}$. For any such $W$, any choice of adelic representatives and any continuous compactly supported function $g$ on the finite product at $S$, put $\varphi=$ `jointLevelTest` of $g$ with the indicated away units. Then
$$
 \sum_b \omega_b(\kappa)e(b)O_b(\varphi)
 = \Bigl(\prod_{v\notin S}d_v(1_{U_v})\Bigr) W(g).
$$
No factorization of $g$ is required. The characters enter through product normalization alone. To apply this with obstruction characters one needs that normalization for the projected obstruction.
