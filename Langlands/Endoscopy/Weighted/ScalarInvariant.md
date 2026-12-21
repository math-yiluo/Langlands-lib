# Scalar restriction of rational class invariants

`GeometricLie.scalar_classInvariant` compares the positive invariants of two rational conjugacy classes. Let $E/F$ be an extension and $i:M_E\simeq N$ an isomorphism of affine groups locally of finite type. Take rational Lie base points $x,y$ with $i_*x=y$. Let $r:T\to M$ and $s:U\to N$ represent their centralizers by commutative groups. Suppose $a:T_E\simeq U$ satisfies $s\circ a=i\circ r_E$, as in `scalarCentralizer_hom_comp`.

For Galois coefficient fields $K/F$ and $L/E$, take an $F$-isomorphism $j:K\simeq L$ respecting the embeddings of a common intermediate field $P$, Galois over both fields, over which $T$ splits. Write $f:M(K)\to N(L)$ and $q:T(K)\to U(L)$ for the maps induced by $j$ and the group comparisons. Write $\rho$ for restriction of automorphisms by $j$. These choices give the class map of `ScalarTorusCup.ofIso` on the underlying pointed cohomology.

Let $g$ and $h$ be the chosen transporters for classes $c$ and $d$. Assume the rational endpoint of $h$ is $N(E)$-conjugate to the scalar image of the endpoint of $g$. Then the class map takes the invariant of $c$ to the underlying class of the invariant of $d$.

## Proof

`ScalarPoints.target` proves $s(q(t))=f(r(t))$ by naturality of the affine point equivalence for base change. `ScalarPoints.adjoint` proves equivariance of tangent transport with respect to $f$, using the adjoint formulas for coefficient change, base change and a homomorphism. Consequently $f(g)$ takes $y$ to the extension of $i_*$ applied to the rational endpoint of $g$. This makes $f(g)$ a transporter and identifies its rational endpoint by injectivity of extension.

Write $z_g$ for `centralizerCocycle`, the cocycle in the representing group determined by $r(z_g(\tau))=g^{-1}\tau(g)$. For $\sigma\in\operatorname{Gal}(L/E)$ one has
$$
s(q(z_g(\rho(\sigma))))=f(g^{-1}\rho(\sigma)(g))=f(g)^{-1}\sigma(f(g))=s(z_{f(g)}(\sigma)).
$$
Cancellation of the centralizer inclusion gives equality of cocycles. Finally `rationalClass_eq_iff` identifies the rational class of $f(g)$ with $d$ by the endpoint hypothesis. The stable orbit parametrization gives `classInvariant_repr`, which permits computing the invariant of $d$ with any transporter in that class. Applying this to $f(g)$ proves the comparison.
