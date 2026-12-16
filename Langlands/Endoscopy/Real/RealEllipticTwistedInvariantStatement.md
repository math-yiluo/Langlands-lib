# Twisted cohomology of marked real elliptic embeddings

The setting is the real even orthogonal case of AGIKMS, arXiv:2410.13504v3, Appendix E.1. The two elements of the comparison are the cocycle of the embedding and the torus part of the transported twisted element. Compare Kaletha–Mezo, arXiv:2605.06922v1, Proposition 5.1.1 and §6.10 pp. 74, 79. Here the ambient inner twist is trivial and the differential on the compact torus is $1-\theta$, where $\theta$ inverts only the last coordinate. This module concerns marked torus data. It does not assert regularity, identify general endoscopic norms or evaluate the other transfer factors.

## Real normalizer

For a signed chart $e$ with complex extension $E$, let $J_E$ exchange the isotropic axes of its last plane only. In complex coordinates it preserves the cross pairing and intertwines the torus rotations with $\theta$. Write $D_E(a)=r_E(a)J_E$. The relation `Realizes` says that $D_E(u)$ on real vectors agrees with the real isometry $\delta$, where the tuple of circle elements $u$ is included in the complex torus.

`RealEllipticTwistedInvariantStatement` states the following real normalizer description.

* Every $u$ has a unique realization of determinant different from one.
* A real orthogonal $\delta$ induces last-coordinate inversion on the marked embedding precisely when it lies outside the special group and has a unique such torus tuple.

This description is derived from the signed plane model. On the last real coordinate the swap acts by $z\mapsto s_{\rm last}\bar z$, a reflection. Multiplying it by arbitrary rotations gives the indicated component. Two elements inducing the same automorphism differ by an element centralizing the embedding, which motivates the classification by tuples of rotations. The module states this real descent and normalizer result.

## The class and its pairing

Take charts $E,F$ of signs $s,t$, and write $T=F^{-1}E$. For an intertwiner $g$ and circle tuple $u$ in the target chart, `Represents` asks that a cycle $(z,v)$ satisfy the two identities

$$r_E(z)=g^{-1}\sigma(g),\qquad D_E(v)=g^{-1}D_F(u)g.$$

The cocycle is recorded before inversion as in `EllipticCohomology.cycles`. The file proves uniqueness of this representative for given $g,u$. The transition preserves the swap and intertwines rotations. For $g=T r_E(a)$ the first coordinate follows from `ComplexChart.cocycle_formula` and the second from $J_E r_E(a)=r_E(\theta(a))J_E$. Together they give

$$ (z,v)=\left((t/s)\,\frac{\sigma(a)}a,\; u\,\frac{\theta(a)}a\right)=\frac{(t/s,u)}{\operatorname{boundary}(a)}. $$

Thus under `RealEllipticStableStatement` every intertwiner gives the same class, represented by the signs $t/s$ and the first $m$ coordinates of $u$. In the sign representative, inversion of the geometric cocycle fixes every sign. For a normalized pairing the module uses `Normalized.opposite_eq` with the inverse frequency and the reciprocal pairing. For dual signs $r$ and nonnegative weights $b$ vanishing at the last coordinate it obtains

$$\operatorname{signLabel}(t/s)(r)\prod_i u_i^{b_i}.$$

The conditional theorem `RealEllipticTwistedInvariantStatement.evaluate` starts with a real isometry inducing the involution, a marked complex special conjugator and a normalized pairing. It gives the component, unique real torus tuple and unique cycle with this evaluation. No inversion of the point coordinate is applied.
