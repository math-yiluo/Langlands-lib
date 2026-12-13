# Spherical double cosets on a product Levi

For a compact open level $K$, `levelDoubleCoset K g` is the Schwartz–Bruhat indicator of $KgK$. It is bi-invariant under $K$. With a volume-one Haar measure, double cosets span the Hecke corner. Using `doubleCosetSphereExpansion` from `SimilitudeSplitSphericalExpansion` and evaluation at each point gives `levelDoubleCoset_expansion`, an equality of Schwartz–Bruhat functions. The standard Levi is closed, hence locally compact, so this applies to `leviLevel_expansion`.

Suppose a group chart identifies the level with a product of finitely many leading levels and one last level. Under that chart membership in the level double coset is equivalent to membership in each factor double coset, since both translating elements can be chosen componentwise. The product of the leading indicators equals one when all those membership conditions hold and vanishes as soon as one fails. Multiplying by the last indicator proves `levelDoubleCoset_product`.

The Levi level criteria give the two specializations `levelDoubleCoset_productMiddle` and `levelDoubleCoset_productMultiplier`. The leading factors have integral general linear levels. The last factor has the hyperspecial level of the smaller similitude group when a middle block is present, and the integral multiplier units otherwise.
