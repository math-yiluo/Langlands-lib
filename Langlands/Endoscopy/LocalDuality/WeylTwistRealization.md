# Realizing elliptic Weyl twists by maximal tori of a quasi-split local group

`WeylTwistRealizationStatement` concerns a quasi-split group $G$ over a
nonarchimedean local field $F$ with separable closure $K$ and
$\Gamma=\operatorname{Gal}(K/F)$. It asserts a `Choice F G` `a`, with maximal
torus $T$, simply connected derived cover $G_{\mathrm{sc}}$ and inverse image
$U$ of $T$ in $G_{\mathrm{sc}}$, with the following property. Let $P$ be any
root datum on $(X^*(U_K),X_*(U_K))$ with `IsRootDatumOf` for the base change of
$U\to G_{\mathrm{sc}}$, let $\rho:\Gamma\to\operatorname{Aut}(P)$ be a
homomorphism whose coweight map at $\sigma$ is the Galois action of
$\sigma^{-1}$ on $X_*(U_K)$, and let $w:\Gamma\to W(P)$ be locally constant
with $\sigma\mapsto w(\sigma)\rho(\sigma)$ multiplicative and elliptic: no
nonzero $\nu\in X_*(U_K)$ is fixed by the coweight maps of all
$w(\sigma)\rho(\sigma)$. Then there are a `Choice F G` `b`, with inverse image
torus $U'$, and a $\mathbb Z$-linear isomorphism $e:X_*(U_K)\to X_*(U'_K)$
carrying the coweight map of $w(\sigma)\rho(\sigma)$ to the Galois action of
$\sigma^{-1}$ on $X_*(U'_K)$, for every $\sigma$.

In other words, every elliptic Weyl twist of the Galois action on the
cocharacters of $U$ is the Galois action on the cocharacters of the inverse
image of another maximal $F$-torus of $G$.

## Mathematical content

The coweight maps of $w(\sigma)\rho(\sigma)$, read at $\sigma^{-1}$, form the
Galois action on $X_*(U_K)$ twisted by a Weyl cocycle $w'$; call $U_{w'}$ the
correspondingly twisted torus. Ellipticity says $X_*(U_{w'})^\Gamma=0$, so
$U_{w'}$ is anisotropic and $X^*(U_{w'})^\Gamma=0$ as well.

A standard route: choose locally constant lifts $n(\sigma)$ of $w'(\sigma)$ in
the normalizer of $U_K$ in $G_{\mathrm{sc}}$. The defect
$n(\sigma)\,\sigma(n(\tau))\,n(\sigma\tau)^{-1}$ is a $2$-cocycle with values
in $U_{w'}$, and the obstruction to correcting $n$ to a $1$-cocycle is its
class in $H^2(F,U_{w'})$ (Serre, *Cohomologie galoisienne*, Ch. I, §5). By
Tate–Nakayama duality for tori over local fields this group is dual to the
completion of $X^*(U_{w'})^\Gamma=0$, so the obstruction vanishes. The
resulting class in $H^1(F,G_{\mathrm{sc}})$ is trivial because $H^1$ of a
simply connected group over a nonarchimedean local field vanishes (Kneser for
$p$-adic fields, Bruhat–Tits in general), so $n(\sigma)=g^{-1}\sigma(g)$ with
$g\in G_{\mathrm{sc}}(K)$. The torus $gUg^{-1}$ is defined over $F$, its image
in $G$ is a maximal $F$-torus $T'$ whose inverse image is $U'$, and $e$ is the
map induced by conjugation by $g$ on cocharacters.

For a torus $T$ in a Borel subgroup defined over $F$, every Weyl twist, not
only the elliptic ones, is realized (Raghunathan, *Tori in quasi-split
groups*, J. Ramanujan Math. Soc. 19 (2004); Gille, *Type des tores maximaux
des groupes semi-simples*, same volume). The statement asks only for elliptic
twists, which is what `LocalEllipticTorusReductionStatement` uses.

This file states the assertion and does not prove it.
