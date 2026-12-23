# The source invariant in twisted conjugacy

`SourceInvariantStatement` realizes the geometric invariant of Kottwitz and Shelstad §5.1 by cycles on the simply connected preimage torus and the image torus. It gives existence exactly on the geometric twisted conjugacy class, independence modulo boundaries for fixed torus data, and the comparison with abelianization of an inverse rational conjugator.

## The class

Let $F$ have characteristic zero, $K=\bar F$, and $\Gamma=\operatorname{Gal}(K/F)$. Fix [source torus data](Transporter.md) at $p\in G(F)$ for the twist $\alpha$. Use $\tau=\operatorname{Int}(p)\alpha$ on the enclosing torus $T$, $D(t)=t/\tau(t)$ and $V=D(T(K))$. Here the image torus is used through its group of geometric points. The complex `twisted` in degrees zero and one is
$$
T_{\rm sc}(K)\xrightarrow{D\circ\pi} V,
$$
with Galois actions and locally constant degree-zero cochains in the [cycle model](../Principal/TorusComplex.md).

For $h=t\pi(g)$ with $h^{-1}p\alpha(h)=q$, take
$$
a_\sigma=\sigma(g)g^{-1},\qquad b=D(t^{-1}).
$$
`IsInv` records precisely such coordinates, using the inclusion of $T_{\rm sc}$ for the first. Central $t$ exists by the lifting result. In that case $b=\alpha(t)t^{-1}$ as in the source. Allowing any $t\in T(K)$ on the left gives the same class. The assertion includes the cocycle condition, the equation $D(\pi(a_\sigma))=b^{-1}\sigma(b)$ and the comparison of two such pairs by multiplication by $(u^{-1}\sigma(u),D(\pi(u)))$ for some $u\in T_{\rm sc}(K)$.

## Rational comparison

The complex `abelian` replaces $V$ by $T(K)$ and $D\circ\pi$ by $\pi$. For $h\in G(F)$, write $h^{-1}=\pi(g_1)t_1$. Then `IsAb` for $h^{-1}$ uses $(\sigma(g_1)^{-1}g_1,t_1)$. Such representatives exist, they are cycles, and `project` sends any of them to a representative for $q=h^{-1}p\alpha(h)$. The map is the identity in degree zero and $D$ in degree one. These statements concern the geometric input to the pairing. No dual cycle or value of a transfer factor is asserted here.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §5.1 pp. 54–56, definition of the source invariant before Theorem 5.1.D and comparison by (5.1.3) and (5.1.4).
