# Proof of the rational realization of stable components

`stableAutomorphism` proves `StableAutomorphismStatement`. Its context is
explained on the page of `Langlands.Stabilization.Geometric.Descent.StableAutomorphism`.

Let $K$ be a field of characteristic zero with algebraic closure $\bar K$. Let
$p:A\to B$ be an induced central torus quotient and $s\in B(K)$. Write $C$ for
the full centralizer of $s$ and $C^\circ$ for its identity component. Let
$k:D\to A$ represent the descendant $p^{-1}(C^\circ)$, with $D$ connected
reductive and quasi-split. For a component $c\in(C/C^\circ)(K)$ the theorem
gives a $K$-automorphism $\psi$ of $D$ and $g'\in A(\bar K)$ with
$(c,g')\in$ `stableLifts` and
$$k(\psi(y))=g'\,k(y)\,g'^{-1}\qquad(y\in D(\bar K)).$$
The argument conjugates $D_{\bar K}$ by a geometric lift of $c$. It then
splits off an inner factor so that the remaining automorphism preserves a
Galois-compatible pinning, and this factor descends to $K$. The pinned
descent follows the same pattern as `exists_pinnedTwist` in
`Langlands.Stabilization.TwistedElliptic.InnerFormPinning`.

Geometric points $D(\bar K)$ appear in two forms: as `Geom D`, and as rational
points of the base change $D_{\bar K}$ (`overClosure D`). They are identified by
`geomEquiv`, which commutes with maps (`baseChangeCoeffEquiv_map`) and with
the Galois action (`baseChangeCoeffEquiv_rationalConjugate`).

## Proof

**A geometric lift.** `stableLiftProjection_surjective` gives
$(c,g)\in$ `stableLifts`. Unfolding that membership gives $b_0\in C(\bar K)$
with image $p(g)$ in $B(\bar K)$.

**Conjugation preserves the descendant.**
`isNormalizedBy_centralizerPreimage` shows that the subgroup functor
$p^{-1}(C^\circ)$ (the range of `descendantι`) is normalized by $p^{-1}(C)$.
On points over any test scheme, the image of a conjugate $hyh^{-1}$ under $p$
is a conjugate of a point of $C^\circ$ by a point of $C$. That lies in $C^\circ$
by `isNormal_range_identityComponentι`. Normalization and representation both
survive base change to $\bar K$ (`IsNormalizedBy.baseChange`,
`IsRepresentedBy.baseChange`), and `mem_centralizerPreimage_baseChange` puts
$g$ in the base-changed $p^{-1}(C)$ using $b_0$. By `range_comp_innerIso_le`,
the composite $\operatorname{Int}(g)\circ k_{\bar K}$ therefore has range in
the base-changed descendant.

**The conjugation automorphism.** `conjIso` factors
$\operatorname{Int}(g)\circ k_{\bar K}$ and $\operatorname{Int}(g^{-1})\circ k_{\bar K}$
through $k_{\bar K}$ by `IsRepresentedBy.factorHom`. The two factorizations are
inverse to each other because $k_{\bar K}$ is a monomorphism
(`IsRepresentedBy.hom_ext`) and $\operatorname{Int}(g^{-1})$ is inverse to
$\operatorname{Int}(g)$ (`innerIso_inv_hom`). The result is an automorphism
$f$ of $D_{\bar K}$ with $k(f(y))=g\,k(y)\,g^{-1}$ on geometric points
(`conjIso_points`, `conjIso_geom`).

**Galois behaviour of $f$.** For $\sigma\in\operatorname{Gal}(\bar K/K)$,
`stableLifts.discrepancy` puts $g\,\sigma(g)^{-1}$ in the descendant. Since $k$
represents it, $g\,\sigma(g)^{-1}=k(v)$ for some $v\in D(\bar K)$, so
$\sigma(g)=k(v)^{-1}g$. Because $k$ is defined over $K$
(`geomMap_conjugate`), `conjIso_conjugate` gives
$$\sigma(f(y))=v^{-1}\,f(\sigma y)\,v .$$
Both sides are compared after applying $k$, which is injective on geometric
points because it is a monomorphism.

**Pinned factor and descent.** `quasiSplitClosurePinning` gives a
Galois-compatible pinning of $D_{\bar K}$. `PinnedTwist.exists_pinned` writes
$f=\operatorname{Int}(r)\circ i$ with $i$ pinned and $r\in D(\bar K)$. The group
identity `twist_discrepancy` turns the law for $f$ into
$$\sigma(i(y))=n_\sigma\,i(\sigma y)\,n_\sigma^{-1},\qquad
n_\sigma=\sigma(r)^{-1}v^{-1}r .$$
`PinnedTwist.inner_on_schemes` promotes this identity to one of morphisms, and
`PinnedTwist.descends` gives a $K$-automorphism $\psi$ of $D$ with
$\psi_{\bar K}=i$.

**The conjugator.** Put $g'=k(r)^{-1}g$. Since $i(y)=r^{-1}f(y)\,r$,
$$k(\psi(y))=k(r)^{-1}g\,k(y)\,g^{-1}k(r)=g'\,k(y)\,g'^{-1}.$$
Finally $(c,g')=(1,k(r^{-1}))\cdot(c,g)$. The first factor lies in
`stableLifts` by `one_geomMap_mem`: the image under $p$ of a geometric point of
the descendant lies in $C^\circ(\bar K)$, which has trivial image in the
component group by `Components.Model.geomMap_eq_one`.
