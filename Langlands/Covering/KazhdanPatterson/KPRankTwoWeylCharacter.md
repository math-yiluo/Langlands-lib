# Character orthogonality for the Weyl coefficients

`weylSection` evaluates the finite sum of inducing forms in a
`StandardExpansion` for one Weyl index and one parameter. This pointwise
realization retains the values needed to check a transformation law before
passing to classes of functions.

At an imaginary parameter `weylVector_restriction` identifies its restriction
almost everywhere with `weylVector` by the finite sum formula for induced
restrictions. The sum inherits left invariance from its summands. For a
commutative Levi, `weylVector_eigen` applies `leviIsometry_restriction` to this
sum and transfers a pointwise norm-one Levi eigenvalue to its weighted
$L^2$ class.

Suppose the two pointwise sums have eigenvalues $z,z'$ for translation by
the same norm-one Levi element. In `weylGram_eq_zero_of_distinct` the
isometry preserves the inner product in `weylGram_inner`, while the two
eigenvalue equations multiply it by $\overline{z'}z$. If this factor
differs from one, the inner product and hence the mixed coefficient vanish.
The two spectral parameters and the underlying expansions may differ.
