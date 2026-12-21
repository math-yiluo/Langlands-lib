# Matching on the joint archimedean test space

This is the part at infinity of the product construction in Arthur,
*A stable trace formula I*, §4, pp. 61–62. Use the local strongly
regular loci, rational classes and normalized factors of
[LocalMatching](LocalMatching.md) together with the quotient measures of
[JointOrbital](JointOrbital.md).

In `InfiniteData.matching` each row is indexed by a tuple \(q\) of
strongly regular target points. The sum runs over the Cartesian product
of the finite sets of matching source representatives. The coefficient of
a tuple \(p\) is the product \(\prod_w\Delta_w(q_w,p_w)\). By
`factor_ne_zero` it is nonzero exactly when every component matches.
A tuple with no image in some component gives an empty sum. The defining
equation compares this sum of weighted source orbital integrals with the
stable target integral at \(q\).

`row_pure` applies the integral product theorem and expands the product of
finite sums. In `matches_pure`, equality at each place therefore implies
joint matching on the product tests. For arbitrary joint tests,
`classicalMatch_iff` gives the equivalent equation in classical integrals.
Indeed `full_eq` multiplies the local discriminant ratios, giving the
source weight divided by the target weight. `row_classical` takes the
nonzero target weight outside the sum, allowing cancellation. These
identities use the same measures throughout and assume the local factors
and transversals as data.
