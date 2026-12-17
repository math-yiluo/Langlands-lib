# Realizing normalizer cocycles of the simply connected cover by maximal tori

`NormalizerCocycleRealizationStatement` concerns a connected reductive group
$G$ over a nonarchimedean local field $F$ with separable closure $K$ and
$\Gamma=\operatorname{Gal}(K/F)$, and a `Choice F G` `a`: a maximal torus $T$
of $G$, a simply connected derived cover $G_{\mathrm{sc}}$ (`a.cover`) and the
inverse image $U$ of $T$ in $G_{\mathrm{sc}}$ (`a.scTorus`, with inclusion
`a.scInclusion`). Let $n:\Gamma\to G_{\mathrm{sc}}(K)$ be locally constant
with $n(\sigma\tau)=n(\sigma)\,\sigma(n(\tau))$, the action of $\sigma$ on
$G_{\mathrm{sc}}(K)$ being `rationalConjugate F K a.cover σ`, and let
$\theta_\sigma$ be automorphisms of $U_K$ such that $n(\sigma)$ normalizes
$U_K$ through $\theta_\sigma$ (`IsNormalizingPoint`: conjugation by
$n(\sigma)$ restricted to $U_K$ is $\theta_\sigma$).

The statement asserts a `Choice F G` `b`, with inverse image torus $U'$, and a
$\mathbb Z$-linear isomorphism $e:X_*(U_K)\to X_*(U'_K)$ (between
`a.scLattice K` and `b.scLattice K`) such that for all $\sigma$ and $\nu$
$$e\bigl((\sigma\cdot\nu)\circ\theta_\sigma\bigr)=\sigma\cdot e(\nu),$$
where $\sigma\cdot{}$ is the Galois action on cocharacters (`torusAction`). So
the Galois action on $X_*(U_K)$ twisted by the normalizer cocycle $n$ is the
Galois action on the cocharacters of the inverse image torus of another
maximal $F$-torus of $G$.

## Mathematical content

This is the realization step in the realization of Weyl twists by maximal
tori; see the page of [`WeylTwistRealizationStatement`](WeylTwistRealization.md).

The class of $n$ in $H^1(F,G_{\mathrm{sc}})$ is trivial, because $H^1$ of a
simply connected semisimple group over a nonarchimedean local field vanishes
(Kneser, *Galois-Kohomologie halbeinfacher algebraischer Gruppen über
p-adischen Körpern* I, II, Math. Z. 88, 89 (1965) for $p$-adic fields;
Bruhat–Tits, *Groupes algébriques sur un corps local* III, J. Fac. Sci. Univ.
Tokyo 34 (1987) in general). So $n(\sigma)=g^{-1}\sigma(g)$ for some
$g\in G_{\mathrm{sc}}(K)$. Then
$$\sigma(gU_Kg^{-1})=\sigma(g)\,U_K\,\sigma(g)^{-1}
  =g\,n(\sigma)\,U_K\,n(\sigma)^{-1}g^{-1}=gU_Kg^{-1},$$
so $gU_Kg^{-1}$ is stable under $\Gamma$ and descends to a maximal $F$-torus
$U'$ of $G_{\mathrm{sc}}$. Likewise, with $p:G_{\mathrm{sc}}\to G$,
the conjugate $p(g)T_Kp(g)^{-1}$ is stable under $\Gamma$, since $p(n(\sigma))$
normalizes the centralizer $T_K$ of $p(U_K)$; it descends to a maximal
$F$-torus $T'$ of $G$ whose inverse image is $U'$, which gives `b`.
Conjugation by $g$ maps cocharacters of $U_K$ to cocharacters of $U'_K$; it is
the isomorphism $e$, and
$$e\bigl(\operatorname{Int}(n(\sigma))(\sigma\cdot\nu)\bigr)
  =\operatorname{Int}(\sigma(g))(\sigma\cdot\nu)=\sigma\cdot e(\nu).$$

This file states the assertion and does not prove it.
