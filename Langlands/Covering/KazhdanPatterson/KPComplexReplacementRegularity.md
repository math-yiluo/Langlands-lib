# Regularity after replacing the complex factors

Write $R(g)=f(B(g)J(y))\prod_v F_v(q(g)_v)$ as in
`KPComplexSphericalInterpolation`. The group identities below use the section
identity at each complex place. In particular every finite right period of $f$
is a period of $R$, since a finite element commutes with $J(y)$ and has trivial
complex coordinates. This proves `kpReplaceComplexFactors_spherical` for every
lifted level away from a set of places.

`KPComplexReplacementRegularity` collects continuity, smoothness at infinity
and finite level for $R$. The theorem `kpComplexReplacementRegularity` proves
these properties when $f$ is continuous of finite level, each $F_v$ is smooth,
the complex splittings are continuous, the local projections are local
homeomorphisms and the lifted levels are open almost everywhere. The cover has
the quotient topology. The lift $J$ is continuous by inserting the complex
coordinates one at a time. Thus $B$ is continuous too. For $t$ near the
identity, $B(t)$ is a finite period of $f$. Consequently at $g$ a smooth slice
is the product of the constant $f(B(g)J(y))$ with the $F_v$ evaluated at
$q(g)_v$ times the $v$-component of the archimedean argument. Each component
is smooth by automatic smoothness of continuous homomorphisms into matrix
units, as in `KPArchimedeanPlaceSmooth`.

`kpReplaceComplexFactors_compactFinite` assumes genuineness of $f$ and compact
finiteness of each $F_v$. For a compact translate at infinity by $t$, $B(t)$
is central in the projection kernel and contributes a scalar. Each $q(t)_v$
is unitary. Pull back the finite-dimensional spans of local translates by the
coordinate maps. As in the finite product argument of `KPRankTwoGaussCompactFinite`,
multiply these spaces successively with the span of the fixed finite factor.
The resulting finite-dimensional space contains every compact translate of $R$.
