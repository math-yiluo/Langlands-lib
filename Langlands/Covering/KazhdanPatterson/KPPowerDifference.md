# The Lie discriminant near a power shift

Let $A$ be a finite-dimensional associative unital algebra over a nonarchimedean
local field $F$, with the module topology. Suppose $n$ is a natural number
with nonzero image in $F$. Put $P(X)=(1+X)^n-1$, let $\ell$ be the rank of the
commutator Lie algebra and write $\Delta$ for `kpLieDelta`, the square root of
the modulus of the coefficient at degree $\ell$ of the adjoint characteristic
polynomial. By `kpPowerShiftDelta`, there is a neighborhood of zero in which
regular $X$ have regular $P(X)$ and

$$
\Delta(P(X)) = \sqrt{|n|_F^{\dim_F A-\ell}}\,\Delta(X).
$$

Here the modulus is defined by Haar scaling, and `kpPowerShiftScale` is the
constant on the right. The condition on $n$ allows a nonunit in the integers of
$F$.

The proof is a direct application of `kpFittingDiscriminant` to a divided
difference. Write $L,R$ for left and right multiplication by $1+X$.
`kpPowerDifference` is $D=\sum_{i=0}^{n-1} L^i R^{n-1-i}$.
Because $L$ and $R$ commute, the geometric sum identity gives
$D\operatorname{ad}(X)=\operatorname{ad}(P(X))=\operatorname{ad}(X)D$.

With the ultrametric algebra norm of `BaseChange.FiniteAlgebraAnalyticNorm`,
$n^{-1}D$ varies continuously in operator norm and is the identity at zero.
Where its distance to the identity is less than one, the ultrametric inequality
makes it norm preserving. This holds on every $D$-stable subspace $Q$ as well.
The unit ball there has finite positive additive Haar measure, so
`map_linearEquiv_addHaar` shows that the normalized restriction has determinant
of modulus one. Thus `kpPowerDifference_det` gives modulus $|n|_F^{\dim_F Q}$
for the determinant of the restriction of $D$ itself, uniformly in $Q$.

The Fitting formula preserves the order of vanishing at zero and takes $Q$ of
dimension $\dim_F A-\ell$ for regular $X$, by `mem_regularSet_iff`. Taking the
square root of the modulus of its trailing coefficient identity gives the result.
