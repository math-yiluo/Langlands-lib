# The middle bounds after extension to an algebraic closure

Let $X$ be separated of finite type over a finite field $k$ of
characteristic different from $\ell$. Write $\pi:\bar X\to X$ for
projection from $X\times_k\bar k$. For the bounded constructible
categories in [Basic](Basic.md),
`Langlands.Geometry.Perverse.GeometricBoundsStatement` asserts that
derived pullback by $\pi$ reflects isomorphisms, that for each $K$
there is an isomorphism
$$
\pi^*D_XK \simeq D_{\bar X}\pi^*K,
$$
and that each of the middle perverse bounds in every degree holds for
$K$ exactly when it holds for $\pi^*K$.

This is the comparison of the arithmetic and geometric support conditions
needed to study pure complexes over finite fields in the setting of
Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100
(1982), §§2.2 and 5.1. The upper bound follows from
[integral pullback](IntegralSupport.md). The lower bound uses
[middle duality](MiddleDuality.md), the geometric base change of the
dualizing complex and weakly étale pullback of internal Hom. The latter
two comparisons are `geometricFiberDualizingComplexIso` and
`upperStarOfMapIhomIso` in `WeilConjectures.WeilSheaf.SmoothPurityVerdierUnitIso`.
The statement only compares objects under duality. Conservativity here
means detection of isomorphisms and makes no assertion of injectivity on
all derived Hom groups.
