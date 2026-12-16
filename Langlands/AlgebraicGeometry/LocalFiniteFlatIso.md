# Detecting an isomorphism on the closed fibre

Let $R$ be a Noetherian local ring with maximal ideal $\mathfrak m$. Let
$p:X\to\operatorname{Spec}R$ and $q:Y\to\operatorname{Spec}R$ be finite
flat and let $g:Y\to X$ be a morphism over the base.
`Langlands.AlgebraicGeometry.LocalFiniteFlatIsoStatement` says that $g$ is an
isomorphism if it induces an isomorphism on the closed fibre.

The hypothesis is written using all scheme points of the closed fibre.
In the convention of `AdicAffinePoints.quotientSpec`, index zero means
$\operatorname{Spec}(R/\mathfrak m^1)$. For every scheme $Z$ with map $b$
to that spectrum and every $x:Z\to X$ over the induced map to the base,
there must be exactly one $y:Z\to Y$ with $g\circ y=x$. Such a $y$ is
automatically over the given base map since $p\circ g=q$. By the universal
property of pullbacks and Yoneda this is the isomorphism condition on the
closed fibre. It includes tests by nonreduced schemes.

## Origin

This internal criterion isolates the passage from a lifted comparison map
to an isomorphism in the approximation problem of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.5, printed pp. 43–44, the cartesian diagram and
Lemma 3.5.2 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
It comes from the finite free module criterion over a local ring. Both
schemes are affine with finite free coordinate modules. A linear map
between such modules that is invertible modulo the maximal ideal has equal
source and target ranks and a unit determinant. The statement uses no
completeness or generic étaleness assumption. This file states the criterion.
