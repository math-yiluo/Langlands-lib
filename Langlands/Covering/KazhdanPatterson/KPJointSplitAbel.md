# Abel transforms on the determinant-norm-one diagonal group

Let $N$ be the determinant-norm-one group, $Z$ its diagonal subgroup,
$K$ the standard compact and $U$ the upper unipotent parametrization.
For $u\in C_c(N)$ and a complex weight $w$, `splitAbelTransform` is
$$
 z\longmapsto \int_{\mathbb A\times K} w(z,x,k)\,
 u\big(k^{-1}zU(x)k\big)\,d(x,k).
$$
The measures are additive Haar on the adèles and Haar on $K$. This is
the unnormalized integral, with no modular character inserted. It is
defined on all of $Z$, including the scalar diagonal.

`compact_splitAbelKernel` gives compact sets of diagonal and integration
variables outside which the test factor vanishes. Indeed $zU(x)$ must
lie in $K\operatorname{tsupp}(u)K^{-1}$. Restrict this compact set to
the closed norm-one Borel and pull it back by `splitBorelChart`. Its
projections bound both coordinates, and $k$ already ranges over $K$.

A continuous weight on a fixed fibre gives integrability there by the
compact bound. For a jointly continuous weight the integral is continuous
by restricting to the common compact region and applying continuity of
parametric integration. The same bound on $z$ gives compact support of
the transform even without a continuity hypothesis on the weight.
