# Transport of the dual-centre factors along an equivalence of character modules

`Langlands.Stabilization.Singular.centreTransport` proves
[`CentreTransportStatement`](CentreTransport.md). Let $F$ be a number field,
$\Gamma=\operatorname{Gal}(\bar F/F)$, and let $L:M\to N$ be a
$\Gamma$-equivariant $\mathbb Z$-linear equivalence between character modules
with open action kernels. Pullback of characters along $L$, $z\mapsto z\circ L$,
has the inverse $z\mapsto z\circ L^{-1}$. Every construction entering
`Coefficient.tauOne` is functorial in the module, so the proof is transport of
structure along these two mutually inverse maps. No arithmetic of $F$ enters.
This is the invariance used in Kottwitz, *Stable trace formula: elliptic
singular terms* (1986), §9.6, pp. 394–395, when the inner form of a centralizer
is changed.

## Component groups

`fixedDualPullbackEquiv L` is the group isomorphism
$\operatorname{Hom}(N,\mathbb C^\times)^\Gamma\to\operatorname{Hom}(M,\mathbb C^\times)^\Gamma$
given by `fixedDualPullback` along $L$, with inverse `fixedDualPullback`
along $L^{-1}$. Both are continuous by `continuous_fixedDualPullback`, since
each evaluation coordinate after pullback is an evaluation coordinate before
pullback. A continuous map sends the connected component of a point into the
connected component of its image (`Continuous.image_connectedComponent_subset`).
Applied to the map and to its inverse, this shows that the isomorphism carries
the identity component onto the identity component
(`map_connectedComponentOfOne_fixedDualPullbackEquiv`). `QuotientGroup.congr`
then gives `componentsEquiv L : Components τ ≃* Components ρ`. On the class of
a fixed character $z$ it is the class of $z\circ L$, by definition
(`componentsEquiv_component`). This is the first conjunct.

## Localization kernels

`characterPullback L` is the linear equivalence $z\mapsto z\circ L$ from
$\operatorname{Hom}(N,\mathbb C^\times)$ to $\operatorname{Hom}(M,\mathbb C^\times)$,
written additively. For the contragredient actions of `centreRep`,
$$
(\sigma z)\circ L = z\circ\tau(\sigma^{-1})\circ L = z\circ L\circ\rho(\sigma^{-1})
=\sigma(z\circ L),
$$
using equivariance of $L$ at $\sigma^{-1}$. Thus `centreRepEquiv L` is an
equivalence of representations, and `Rep.mkIso` makes it the isomorphism
$c$ : `centreRep τ ≅ centreRep ρ`. By construction, `c.hom z` is
$z\circ L$.

A map of coefficients $f:A\to B$ commutes with restriction along a continuous
homomorphism. On cohomology, restriction followed by $f$ equals $f$ followed by
restriction (`ProfiniteCohomology.map_coeffMap` and
`GaloisCohomology.map_comp_coeffMap`). Hence a class that vanishes under
`localCohomologyMap` at a place still vanishes after `coeffMap f`
(`localCohomologyMap_coeffMap_eq_zero`). By `mem_absoluteSha`, `coeffMap f`
therefore maps `absoluteSha ι A n` into `absoluteSha ι B n`
(`coeffMap_mem_absoluteSha`). For an isomorphism $c$ the maps `coeffMap c.hom n`
and `coeffMap c.inv n` are mutually inverse, by `coeffMap_comp` and
`coeffMap_id`. They restrict to the additive equivalence `absoluteShaEquiv ι c n`
of the subgroups of locally trivial classes. With `PlaceEmbeddings.standard F`
and $n=1$ this is an equivalence $e$ from `kerOne τ hτ` to `kerOne ρ hρ`.
On underlying classes $e$ is `coeffMap c.hom 1`, which is the second conjunct.

## The factor `tauOne`

`tauOne` is `Nat.card (Components _)` divided by `Nat.card (kerOne _ _)` in
$\mathbb Q$. `Nat.card_congr`, applied to `componentsEquiv L` and to $e$, shows
that numerator and denominator agree for $\tau$ and $\rho$. This needs no
finiteness, because `Nat.card` is invariant under any bijection.
