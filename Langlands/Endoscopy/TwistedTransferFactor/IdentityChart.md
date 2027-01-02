# Norm charts for inner twists

`IdentityChartStatement` states that a geometric norm chart for an inner source twist has trivial pinned action, twisting determinant one and an isomorphism of tori as its quotient map. The identity twist is the case $z=1$.

Let $G,H$ be affine group schemes over an algebraically closed field $K$ of characteristic zero. A [norm chart](../SimultaneousTransfer/GeometricNorm.md) for automorphisms $\alpha,\theta$ supplies split pinnings, in particular connected reductivity, and origins $e,e'$. Suppose $\alpha=\operatorname{Int}(z)$ for $z\in G(K)$. Write $i:T\to G$ for the pinned inclusion on the source and $T_H$ for the pinned target torus. Then

* $ez\in i(T(K))$ and the pinned automorphism $\operatorname{Int}(e)\circ\alpha$ is the identity on $G$.
* Its action on $T$ is the identity, and the determinant of one minus its differential on the quotient by the fixed subspace is one.
* The underlying group scheme morphism of $\xi:T\to T_H$ is an isomorphism.

## Origin

This is a consequence of the [KS norm coordinates](Norm.md) and rigidity of pinned automorphisms. The principal cocharacter has centralizer $i(T)$ and is fixed by the pinning automorphism. Hence $ez$ belongs to the torus, which forces the induced action on the torus to be trivial. The chart kernel condition then makes the kernel trivial on geometric points. Characteristic zero is important when passing from these points to the kernel scheme. No regular representative is needed. The assertion concerns the given chart and imposes no normalization on its two origins beyond the chart axioms.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–29 for the pinned coordinates and torus quotient, §4.5 p. 46 for the fourth factor.
