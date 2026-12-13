# The Gauss series from the sum of local Jacquet products

`gaussFlatJacquetSum` is the rational torus sum on the product side of
Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 120, evaluated at the
rational lift of the diagonal with entries \(X,1\). It uses the deformed
local test vectors. At each infinite place the measure is transported from
complex volume. The sum omits the global measure comparison constant.

Let \(s=\nu_0-\nu_1\), let \(E(\nu)\) be `inverseEulerProduct` at one for
the shifted root character, and let \(J(\nu)\) be this Jacquet sum. For
self-dual finite measures and a genuine induced test tensor with complex
factors from `GaussComplexFamilies`, `gaussFlatJacquetSum_eq_normTwist`
gives the formula
\[
 E(\nu)^{-1} J(\nu) = C_{\rm fin} B(\nu) G(s),
 \qquad \sigma + \Re(s) > 3/2.
\]
Here \(\sigma\) is the original absolute exponent, \(C_{\rm fin}\) is
`finiteGaussExpansionConstant`, \(B\) is `GaussComplexFamilies.factor`,
and \(G\) is the norm-twisted Gauss series for the inverse of the genuine
character. This is the comparison with the calculation in §II.3, pp. 129–134.

For every torus index the product at infinity is its infinite weight times
\(W B(\nu)\) by `gaussFlatInfiniteJacquetProduct`. Pulling the common
factor out of the sum leaves exactly the expression for the finite
Whittaker coefficient after including \(E(\nu)^{-1}\). Applying
`gaussFlatFiniteWhittakerCoefficient_eq_normTwist` contributes a factor
\(W^{-1}\), cancelling the unit \(W\). This identity concerns the local
product expression and uses no global unfolding theorem.
