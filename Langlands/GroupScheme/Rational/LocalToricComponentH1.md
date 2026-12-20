# Local first cohomology for a group whose identity component is a torus

Let $F$ be a nonarchimedean local field of characteristic zero, $K$ an
algebraic closure and $Z$ a smooth affine commutative group scheme over $F$.
Suppose $T=Z^\circ$ is a torus. Then `localToricComponentH1Finiteness` gives
a finite family of continuous cocycles meeting every class in $H^1(F,Z)$,
in the sense of [HasFiniteGaloisH1](LocalTorusH1FinitenessStatement.md).
This extends the [local torus result](LocalTorusH1FinitenessProof.md) to
include the possibly disconnected centralizers of strongly regular twisted
points. The proof uses the component quotient on geometric points.

## Projected cocycles

Write $\pi$ for the [projection](../IdentityComponentRationalQuotient.md)
of $Z(K)$ to $W=Z(K)/(Z_K)^\circ(K)$. This is a finite group, with the
[Galois action](../IdentityComponentRationalGalois.md) induced from $Z(K)$.
Choose a point above each element of $W$. By
[`exists_finite_fixing_rationalPoints`](TorusTransporterWeylCocycle.md),
a single finite intermediate field has fixing subgroup acting trivially on
all these points and therefore on $W$. Projecting a continuous cocycle by
$\pi$ preserves its cocycle law and triviality on a finite extension's
fixing subgroup. Thus `ToricComponentH1.finite_component_cocycles` follows
from [finiteness of the actual cocycles with finite coefficients](../../LocalField/FiniteGaloisCocyclesProof.md).

## Fibres of the projection

Let $j:T(K)\to Z(K)$ be the inclusion. The comparison `baseChangeIso`
identifies $T_K$ with $(Z_K)^\circ$ compatibly with the two inclusions.
Consequently `exists_neutral_of_component_one` lifts each point of
$\ker\pi$ through $j$. If cocycles $c,d$ have the same projection, define
$b$ by

$$j(b_\sigma)=c_\sigma/d_\sigma.$$

Commutativity of $Z$, Galois equivariance of $j$ and its injectivity give
the cocycle law for $b$. It is trivial on the fixing subgroup of the
compositum of the two finite extensions used for $c,d$. This proves
`component_cocycle_difference`. The same commutativity and compositum
argument gives `component_cocycle_product` for $j(r)d$ with $r$ a
continuous $T$-cocycle.

For each realized projected cocycle $a$, fix one lift $d_a$. Take a finite
family $r_i$ representing the torus cohomology. If $c$ projects to $a$,
apply the preceding construction with $d=d_a$ and choose $i,t$ with
$b_\sigma=t^{-1}r_i(\sigma)\sigma(t)$. Then

$$c_\sigma=j(t)^{-1}\bigl(j(r_i(\sigma))d_a(\sigma)\bigr)\sigma(j(t)).$$

Thus the finite family indexed by $(a,i)$ meets all classes. Only projections
that occur are used, so surjectivity on cohomology is unnecessary.
