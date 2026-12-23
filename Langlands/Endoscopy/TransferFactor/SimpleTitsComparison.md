# Simple Tits representatives and a rational splitting

`SimpleTitsComparisonStatement` in `Langlands.Endoscopy.TransferFactor.SimpleTitsComparison`
states the rank-one comparison needed to interpret the normalizing products of
`TitsSection` over a separable closure $K/F$. It assumes an affine group scheme
locally of finite type over $F$, pinning data `d` and `IsRationalSplitting d`.
The data include split connected reductivity over $K$ and a split maximal torus
with a reduced root datum. Write $p$ for `d.toSplitPinning`.

* For each simple root $a$, a point satisfying `IsSimpleTitsElement p a` equals
  `p.titsNormalizerPoint a` or else $2=0$ in $K$ and the point is the identity.
* If $b=\sigma a$ for $\sigma\in\operatorname{Aut}(K/F)$, the action on $G(K)$
  carries the canonical lift of $a$ to that of $b$. The identification of the
  points of the base change with $G(K)$ is `basePoints`.

## Origin and characteristic two

The comparison is derived from the rank-one normalization in Langlands and Shelstad,
*On the definition of transfer factors* (1987), §2.1, PDF p. 8, and its use in
§2.3, PDF p. 11 (`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).
The paper works in characteristic zero. Here the canonical point of
`Langlands.GroupScheme.Rational.TitsNormalizer` uses the unique pair of opposite
factors around the normalized root point at $1$. In the rank-one matrix model the
product in `IsSimpleTitsElement` has rows $(1-c,2-c)$ and $(-c,1-c)$, where
$-c$ is the lower left entry of the middle factor. The antidiagonal possibility
has $c=1$ and gives the canonical point. The diagonal possibility has $c=0$ and
$2=0$. Indeed, in characteristic two the trivial opposite homomorphism satisfies
its equivariance condition and $x_a(1)^2=x_a(2)=1$. Thus the normalizer test
alone cannot force a representative of the indicated reflection in that case.
The Galois assertion concerns the canonical points, for which the normalized
positive root point and its unique opposite factors determine the product.
This module states both assertions without proving them.
