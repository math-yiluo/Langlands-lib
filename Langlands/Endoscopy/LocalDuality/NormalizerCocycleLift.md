# Lifting elliptic Weyl cocycles to normalizer cocycles

`NormalizerCocycleLiftStatement` concerns a connected reductive group $H$
over a nonarchimedean local field $F$ with separable closure $K$ and
$\Gamma=\operatorname{Gal}(K/F)$, and a maximal $F$-torus $i:U\to H$. Assume
that the base change $H_K$ is affine over $K$. Let $P$ be a root datum on
$(X^*(U_K),X_*(U_K))$ with `IsRootDatumOf` for the base change
$i_K:U_K\to H_K$. Let $\rho:\Gamma\to\operatorname{Aut}(P)$ be a homomorphism
whose coweight map at $\sigma$ is the Galois action of $\sigma^{-1}$ on
$X_*(U_K)$ (`torusAction F K U σ⁻¹`). Let $w:\Gamma\to W(P)$ be locally
constant, with $\sigma\mapsto w(\sigma)\rho(\sigma)$ multiplicative, and
elliptic: no nonzero $\nu\in X_*(U_K)$ is fixed by the coweight maps of all
$w(\sigma)\rho(\sigma)$.

The statement asserts a locally constant map
$n:\Gamma\to H(K)$ (`rationalPoints (baseChanged F K H)`) with

- the cocycle identity $n(\sigma\tau)=n(\sigma)\,\sigma(n(\tau))$, where
  $\sigma$ acts on $H(K)$ by `rationalConjugate F K H σ`;
- for every $\sigma$, an automorphism $\theta_\sigma$ of $U_K$ such that
  $n(\sigma)$ normalizes $U_K$ through $\theta_\sigma$
  (`IsNormalizingPoint`: conjugation by $n(\sigma)$ restricted to $U_K$ is
  $\theta_\sigma$), and for every cocharacter $\nu$
  $$(\sigma\cdot\nu)\circ\theta_\sigma
    =\operatorname{coweight}\bigl(w(\sigma^{-1})\rho(\sigma^{-1})\bigr)(\nu).$$

Here $\sigma\cdot\nu$ is `torusAction F K U σ ν` and $\nu\circ\theta_\sigma$
is the composite `ν ≫ θ.hom`. Since $\rho(\sigma^{-1})$ has coweight map
$\nu\mapsto\sigma\cdot\nu$, the right side is the Galois action of $\sigma$
modified by a Weyl element. The map
$\sigma\mapsto\operatorname{coweight}(w(\sigma^{-1})\rho(\sigma^{-1}))$ is a
homomorphism to $\operatorname{Aut}(X_*(U_K))$, because both
$\sigma\mapsto\sigma^{-1}$ and `RootPairing.Equiv.coweightEquiv` reverse
products. The conclusion says that $\sigma\mapsto\operatorname{Int}(n(\sigma))
\circ\sigma$, a Galois action on $X_*(U_K)$ because $n$ is a cocycle, is this
twisted action.

## Mathematical content

This is the lifting step in the realization of Weyl twists by maximal tori;
see the page of [`WeylTwistRealizationStatement`](WeylTwistRealization.md).
Write $w'(\sigma)$ for the Weyl element through which the twisted action
differs from the Galois action of $\sigma$. Over the separably closed field
$K$ the torus $U_K$ is split, and the Weyl group of $P$ is the image of the
action of the normalizer $N_{H}(U)(K)$ on characters, with kernel the
centralizer $U(K)$. In the Library this is `WeylGroupStatement`, proved by
`Langlands.GroupScheme.weylGroup`. So each $w'(\sigma)$ lifts to some
$n'(\sigma)$ in the normalizer; as $w$ is locally constant, the lifts can be
taken locally constant. The defect
$$c(\sigma,\tau)=n'(\sigma)\,\sigma(n'(\tau))\,n'(\sigma\tau)^{-1}$$
lies in $U(K)$, and it is a $2$-cocycle for the twisted Galois action
$t\mapsto n'(\sigma)\,\sigma(t)\,n'(\sigma)^{-1}$ on $U(K)$, that is, with
values in the twisted $F$-torus $U_{w'}$ whose cocharacter module is
$X_*(U_K)$ with the twisted action. The lifts can be corrected by a locally
constant map $\Gamma\to U(K)$ to a $1$-cocycle exactly when the class of $c$
in $H^2(F,U_{w'})$ vanishes (Serre, *Cohomologie galoisienne*, Ch. I, §5).

Ellipticity says $X_*(U_{w'})^\Gamma=0$, so $U_{w'}$ is anisotropic and
$X^*(U_{w'})^\Gamma=0$. By Tate–Nakayama duality for tori over a local field,
$H^2(F,U_{w'})$ is dual to the profinite completion of $X^*(U_{w'})^\Gamma$
(Milne, *Arithmetic Duality Theorems*, Ch. I, §2), hence $H^2(F,U_{w'})=0$
and the corrected lifts form the cocycle $n$. Correcting by elements of
$U(K)$ does not change the conjugation action on $U_K$, so the formula for
$\theta_\sigma$ is kept.

The group $H$ is any connected reductive group here. The statement is
applied to the simply connected cover of a quasi-split group in
[`WeylTwistRealizationReductionStatement`](WeylTwistRealizationReduction.md).

This file states the assertion and does not prove it.
