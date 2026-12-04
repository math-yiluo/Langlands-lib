# The equal-factor coefficient in power-tensor coinduction

On the locally split \(\mu_n(F)\)-cover of two equal positive blocks over
a nonarchimedean local field \(F\), use the block inclusions of the given
cocycle comparison. The integer \(n\) is nonzero in \(F\) and annihilates
the central coefficient group.

Let the two factors be the same admissible irreducible unitary genuine
representation. In the finite-index coinduction of their determinant-power
tensor, extend the pure tensor `a ⊗ a` by zero. Test the value at the identity
against the same tensor using the positive product form.

For a linear block parameter `x`, let `j x` be an actual lift of its first
block inclusion. Its signed Weyl conjugate times its inverse projects to
`diag(x⁻¹,x)`. The tested coefficient vanishes unless `det x` is an `n`-th
power, by the support of the extended vector. On determinant powers the
Weyl conjugate is the second block inclusion with the same coefficient
coordinate. The tensor action is then the first action by the inverse
and the second action by the original lift. Invariance of the unitary
factor form makes these two coefficients complex conjugates. Their product
is the squared norm of the single coefficient. At the inverse scalar
powers coming from a uniformizing element, the block lift is central and
acts by a nonzero scalar, so the coefficient is strictly positive.

The `n`-th power of a lift of the uniformizing first-block scalar is
central in the covered Levi. It lies in the determinant-power subgroup
and acts on the power tensor by the first factor's scalar. The same scalar
acts on its finite-index coinduction. The finite-shell argument of
`CoverJacquetCentralDifference` now gives the asserted nonzero difference
of the normalized Jacquet action and that scalar.

Thus `exists_kpPowerCoinduction_centralDifference` provides a central
element of the covered Levi, a scalar by which it acts on the coinduction,
a vector of the coinduction, and a section of the normalized parabolic
induction whose every value is zero or the parabolic action on that vector.
The central element does not act by the scalar on the class of this section
in the normalized upper Jacquet module.
