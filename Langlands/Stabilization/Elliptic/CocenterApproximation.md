# Cocenter approximation for the centralizer torus

`CocenterApproximationStatement` isolates the arithmetic input of the image calculation in the proof of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Theorem 6.6, pp. 383–384: Kneser's vanishing theorem at the finite places and the density of the rational points of the cocenter $C = G/G_{\mathrm{der}}$ in its points at the infinite places (Kottwitz writes $D$ for $C$). It is formulated in the coordinates of a `RegularDatum`, without constructing the cocenter as a group scheme.

## Notation

Let $K$ be the algebraic closure of the number field $F$, $\mathbb A$ the adeles of $F$, $B = K\otimes_F\mathbb A$, and $\Gamma = \mathrm{Gal}(K/F)$, acting on $B$ through the first factor. For a `RegularDatum` $r$ write $T$ for the maximal torus `r.a.torus` of $G_0$, $T_1$ for `r.a.scTorus` with $\iota\colon T_1\to T$ the map `r.a.scToTorus`, $d\colon D\to G$ for `r.d`, and $\psi_B\colon G_0(B)\to G(B)$ for the inner twist `r.ψ` evaluated at the point $\operatorname{Spec}B\to\operatorname{Spec}K$ given by $K\to B$, $x\mapsto x\otimes 1$. The map $T(B)\to G(B)$ in the statement is $\psi_B$ composed with the inclusion of $T$ in $G_0$; $K$-points are sent to $B$-points by `geometricDiagonal`, and $G(\mathbb A)$ is sent to $G(B)$ by `TensorGaloisPoint.extend`.

## Statement

For a regular elliptic datum, let $t\in T(B)$ be such that $t\,\sigma(t)^{-1}\in\iota(T_1(B))$ for every $\sigma\in\Gamma$, and let $g\in D(B)$. Then there are $w\in T(K)$, elements $\varepsilon_\sigma\in T_1(K)$ with $\iota(\varepsilon_\sigma)=w\,\sigma(w)^{-1}$ for all $\sigma$, $u\in D(B)$ and $k\in G(\mathbb A)$ with

$$\psi_B(w\,t)\,d(g) = d(u)\,k \quad\text{in } G(B).$$

## Mathematical origin

The image of $T(B)$ in $C(B)$ under $\psi_B$ is Galois equivariant, because $\sigma\psi$ and $\psi$ differ by an inner automorphism, and its kernel is $\iota(T_1(B))$, the intersection of $T$ with the derived group of $G_0$. The hypothesis on $t$ therefore says that the image $\bar t$ of $t$ in $C(B)$ is Galois invariant, so $\bar t\in C(\mathbb A)$. Since $G_{\mathrm{der}}$ is simply connected, the map $G(F_v)\to C(F_v)$ is surjective at every finite place by Kneser's theorem $H^1(F_v,G_{\mathrm{der}})=1$, and integral points lift at almost all places; at the infinite places the image of $G(F_\infty)$ is an open subgroup of $C(F_\infty)$, and $C(F)$ is dense in $C(F_\infty)$. Together these give $C(\mathbb A)=C(F)\cdot\operatorname{im}G(\mathbb A)$, so $\bar t = c\,\bar k$ with $c\in C(F)$ and $k\in G(\mathbb A)$. Over the algebraically closed field $K$ the torus $T$ maps onto $C$, so $c^{-1}$ is the image of some $w\in T(K)$; Galois invariance of $c$ puts $w\,\sigma(w)^{-1}$ in the kernel $\iota(T_1(K))$. Finally $\psi_B(wt)\,d(g)\,k^{-1}$ has trivial image in $C(B)$, so it lies in $d(D(B))$.

This file states the result and does not prove it.
