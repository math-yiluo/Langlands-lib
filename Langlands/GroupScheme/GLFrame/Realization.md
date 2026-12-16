# Realizing the affine frame functor by left torsors

In `Langlands.GroupScheme.GLFrame`, fix a natural number $r$. For a commutative
ring $R$ let `group R r` be the general linear group scheme on `Fin r` over
$\operatorname{Spec}R$. The groupoid `Torsor R r` consists of its left fppf
torsors with equivariant isomorphisms. For $f:R\to S$, `Point X f` is a map
from $\operatorname{Spec}S$ to the underlying scheme of $X$ over
$\operatorname{Spec}R$, and `restrictPoint` is precomposition with a map of
tests. `matrix` reads off a group point by the affine coordinates of
`GeneralLinear.affinePointsEquiv`.

`RealizationStatement` says that for every $r$ there exists a `Realization r`.
This consists of a functor for each $R$ from finite projective modules of
constant stalk rank $r$ with linear isomorphisms to `Torsor R r`, and bijections
on all affine tests identifying points of the torsor of $P$ with

$$\operatorname{Isom}_S(S^r,S\otimes_R P).$$

These bijections commute with further restriction of tests and with the maps
induced by module isomorphisms. Left multiplication on the torsor corresponds
to precomposition of the frame by the inverse matrix. For the standard free
module, `Realization.standardPoint` is the point over the identity corresponding
to `standardFrame`.

This is the representability part of the frame description of vector bundles,
formulated internally to connect the algebraic frames of `GLFrame.Basic` with
scheme torsors. The statement makes no reducedness or field assumption. It does
not assert full faithfulness or essential surjectivity.
