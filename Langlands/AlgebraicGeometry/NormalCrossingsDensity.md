# Density of strict normal crossings complements

`IsStrictNormalCrossingsComplement.dense_range` proves density from the
Library's local coordinate definition. Each chart pulls back the basic
open of the product of a subset of the affine coordinates. The product
is nonzero in the coordinate ring of affine space, so its basic open is
nonempty and dense by irreducibility. The étale coordinate map is open
and its inverse image of that dense open is dense in the chart.
Continuity of the chart inclusion puts every point of the ambient scheme
in the closure of the complement.

This gives the density consequence of the simple normal crossings
boundary in Kollár's Theorem 36(3).
[Kollár, arXiv:math/0508332v3, Definition 24, p. 18, and Theorem 36(3), p. 25](https://arxiv.org/abs/math/0508332v3)
