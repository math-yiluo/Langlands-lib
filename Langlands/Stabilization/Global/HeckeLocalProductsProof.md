# Correlations on the span of one-place slices

`heckeLocalProducts` proves [HeckeLocalProductsStatement](HeckeLocalProducts.md)
assuming [HeckeCorrelationStatement](HeckeCorrelation.md). Fix $v\in S$,
a local Haar measure $da$, a local test $p$ and $g\in G(F_v)$. The same test
$$
q(x)=\int_{G(F_v)}p(a)\overline{p(x^{-1}ag)}\,da
$$
will give the operator product for every `TestAction` preserving the inner
product with this choice of measure.

## Local membership

Write $J$ for the kernel of the projection at $v$. The inserted local
subgroup commutes with $J$, so multiplication gives a topological group
isomorphism $e:G(F_v)\times J\to G(\mathbb A_F)$.

The unit in `ProductAt` has value one at the identity because the central
subgroup is trivial. Its restriction $r$ to $J$ is an away test, continuous
with compact support by the closed embedding. The splitting at $v$ gives a
symmetric adelic test $f$ with $f(e(a,b))=p(a)r(b)$. Its restriction to
the local subgroup is $p$, proving continuity and compact support of $p$.

Transport the product of $da$ and a Haar measure $db$ on $J$ by $e$.
Let $C$ be the resulting adelic correlation of $f$ translated by $e(g,1)$.
Since $e(x,1)^{-1}e(a,b)e(g,1)=e(x^{-1}ag,b)$, `tensor` gives
$$
C(e(x,1))=q(x)\int_J |r(b)|^2\,db.
$$
The integral is finite by compact support and continuity, and strictly
positive since $r(1)=1$. The assumed adelic closure gives $C$ in the Hecke
space. It is symmetric since the local automorphisms are identities.
The slice $x\mapsto C(e(x,1))$ therefore lies in `localTests`. Scaling it
by the inverse of the integral gives $q$ in the same space.

## The operator identity

By `adelicHaarUnimodularity` the fixed adelic Haar measure is right
invariant. The modular character restricts to the local modular character
by `modularCharacter_ofPlace`, so the given local Haar measure is also
right invariant and hence invariant under inversion.

Write $T$ for the integrated action of a unitary realization. Put
$w(a)=\overline{p(a^{-1}g)}$. Both $p$ and $w$ are integrable, so we can
integrate $w$ without having to show it belongs to `localTests`. The
substitution $a=gb^{-1}$ preserves the measure. In matrix coefficients
it gives
$$
\langle T(w)u,v\rangle
=\int p(b)\langle u,\pi(b)\pi(g^{-1})v\rangle\,db
=\langle \pi(g)T(p)^*u,v\rangle,
$$
where the inner product is linear in the second variable. Finally
$w(a^{-1}x)=\overline{p(x^{-1}ag)}$, so $q=p*w$.
`integratedActionConvolution` now gives
$T(q)=T(p)T(w)=T(p)\pi(g)T(p)^*$.
