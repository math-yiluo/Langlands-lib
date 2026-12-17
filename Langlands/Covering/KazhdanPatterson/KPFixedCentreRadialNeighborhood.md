# Radial tests near the infinite compact subgroup

Suppose the number field is totally complex, and the exponent $n$ is positive.
`exists_archLinearPower_support` gives a constant radius $R$ for which
`archLinearPower` at index zero is positive in real part at the identity and
has nonzero set contained in any given open neighborhood of
`standardInfiniteCompact`. The index zero test is the first convolution
factor. The support conclusion concerns `Function.support`, before closure.

The definition `archPlaceHeight` applies `radialHeight` to the matrix in a
complex completion, using the same chart as the test. For an invertible
matrix of size $r$ with singular squares $x_i$, its height is

$$\sum_i (x_i^n + x_i^{-n}).$$

Each summand is at least two by the square inequality for $x_i^n-1$.
If the sum is at most $2r$, every $x_i$ must be one. The unitary
diagonalization of the Gram matrix then gives unitarity of the transpose
and hence of the original matrix. At the identity the height equals $2r$.
The mixed coordinates in `mem_standardInfiniteCompact_iff` identify this
unitary condition at every place with membership in the standard compact,
since there are no real places.

By the cutoff formula and positivity of the weight, the initial tensor is
nonzero exactly where each height is strictly below its radius. Take the
compact closure of the nonzero set for the constant radius $2r+1$, using
`archLinearPower_scaled` for compactness. Outside the prescribed open set,
at least one continuous height exceeds $2r$ and stays above some strictly
larger bound on a neighborhood. Inside the open set there is no constraint
on the bound. Compact induction combines these local bounds by taking
minima. Taking the minimum also with $2r+1$ keeps the smaller nonzero set
inside the original compact set. The resulting radius still exceeds $2r$,
so the real nonnegative tensor is positive at the identity.
