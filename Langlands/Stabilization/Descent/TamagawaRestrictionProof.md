# Lifting a boundary in the restriction diagram

`Langlands.Stabilization.Descent.tamagawaRestriction` proves
`TamagawaRestrictionStatement` by working on cocycles for the diagram of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.14, pp. 911 and 913.

Write \(g\) for `D.g`. Since `D.A` is trivial, a source cocycle has the
form \((1,b,c)\), with \(\sigma c=g(b_\sigma)c\). Thus \(c\) gives an
invariant class modulo the image of \(g\) (the private homomorphism
`projectClass`). This map kills boundaries. Conversely, if \(c=g(t)\),
injectivity gives \(b_\sigma=\sigma t/t\), so the cocycle is a boundary.
To lift an invariant class with representative \(c\), choose \(b_\sigma\)
with \(g(b_\sigma)=\sigma c/c\). Then \(b\) is the composite of a left
inverse of \(g\) with \(\sigma\mapsto\sigma c/c\), which is locally constant
because the action on `D.C` is discrete; injectivity gives the cocycle
equation of \(b\). These constructions prove that the map on classes is
an isomorphism, and it is the isomorphism `e` of the statement, so the
equation for the last coordinate holds by definition.

Suppose now that a source class, represented by \((1,b,c)\), maps to
zero. Its image is then the boundary of a pair \((u,s)\) with \(s\) in
`R.B`; lift \(s\) through the bijection `φ.b` to \(t\) in `D.B`. As
`R.A` is trivial, the boundary equations, the equivariance of `φ.b`
and the commuting square for `φ.c` give
\[
 b_\sigma=\sigma t/t,\qquad \varphi_c(c)=\varphi_c(g(t)).
\]
Hence \(c/g(t)\) is invariant, belongs to the kernel of `φ.c` and
represents the same class in the quotient as \(c\). In the other
direction an invariant kernel element \(z\) gives the cocycle
\((1,1,z)\) mapping to the trivial cocycle. This proves the image
description of the kernel. For the cardinal identity, transport of
index along the isomorphism gives
\([(\operatorname{coker}g)^\Gamma:\operatorname{im}(\mathrm{res})]
=[D.H^0:\ker\varphi_*]\), the first isomorphism theorem identifies the
latter with \(|\operatorname{im}\varphi_*|\) (`Subgroup.index_ker`), and
\([R.H^0:\operatorname{im}\varphi_*]\,|\operatorname{im}\varphi_*|=|R.H^0|\)
(`Subgroup.index_mul_card`), with the convention that infinite
cardinals and indices are zero.
