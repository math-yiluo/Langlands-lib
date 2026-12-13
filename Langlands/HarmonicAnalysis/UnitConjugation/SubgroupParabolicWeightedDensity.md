# Restriction of compact averaging in weighted parabolic descent

`SubgroupParabolicWeightedDensity` generalizes the conclusion of
`IdempotentParabolicWeightedDensityStatement` to a compact open subgroup
$K$ contained in a compact open $K_1$ giving the parabolic factorization.
Both carry the restrictions of the same two-sided unit Haar measure. Assume
the Levi contains an ambient regular point. Given a locally integrable Levi
density with compact bounds after multiplication by the Levi adjoint weight,
its pairing against the parabolic constant term averaged over $K$ admits a
locally integrable ambient density with compact bounds after multiplication
by the ambient adjoint weight.

The proof of `subgroupParabolicWeightedDensity` adapts
`idempotentParabolicWeightedDensity`. For a nonnegative measurable test,
integrate first over the compact group. The resulting inner integral is
monotone under enlargement from $K$ to $K_1$ by monotonicity of restriction.
The upper determinant depends only on the Levi coordinate, so this gives the
same upper volume bound as `idempotentParabolicVolume` gives for $K_1$.
Its weight is positive almost everywhere, yielding absolute continuity.
On compact preimages the Levi bound and the upper determinant control the
ambient weighted norm by the discriminant identity. The bounded weighted
pushforward estimate and uniqueness on compact open tests give essential
bounds for the density from `idempotentParabolicAveragedDensity`. A compact
exhaustion permits choosing a representative satisfying pointwise bounds.
