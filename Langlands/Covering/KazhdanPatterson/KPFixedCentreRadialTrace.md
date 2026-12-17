# Nonvanishing for a matching radial convolution square

`DetectsKPSourceByRadialSquares` requires that the index one ordinary radial
tensor realize a smooth compact kernel with nonzero trace on the specified
summand. `exists_detecting_radialSquares` gives such radii for a spherical
source over a totally complex field. `exists_archPowerFactors_sourceTrace` chooses
radii for the tests in `HasArchPowerFactors` at index one. Every pair with
those infinite factors satisfies `HasKPInfiniteSourceTrace` for the given
ordinary cuspidal summand, assumed spherical at infinity. The choice is
independent of the finite factors. The matching property of these tests
before central averaging is `HasArchPowerFactors.infiniteMatch`.

The underlying result `exists_archLinearPower_trace` applies to a unitary
representation with a nonzero spherical vector and trace-class integrated
operators for smooth compact kernels. Write $x$ for the vector. The real
part of $\langle x,\pi(y)x\rangle$ equals $\|x\|^2$ on the standard compact
subgroup, so it is positive on an open neighborhood. By
`exists_archLinearPower_support`, the initial tensor $g$ can be chosen
nonnegative there, strictly positive at the identity and zero outside that
neighborhood. Its smoothness follows by multiplying the local smooth
functions of `linearPower_input`. Integrating the real matrix coefficient
against $g$ gives a strictly positive number by positivity of Haar measure
on open sets. In particular $T=\pi(g)$ is nonzero.

The chosen Haar measure at infinity is a scalar multiple of an
inversion-invariant product Haar measure. Inversion in the correlation
integral and $g(y^{-1})=\overline{g(y)}$ identify the correlation with
$g*g$. By `IsScaledPowerFamily.convolution`, this equals $a$ times the
index one test for a positive real $a$. The normalized correlation thus
supplies a smooth compact kernel for that test. Its integrated operator is
$a^{-1}T^*T$ by `integrated_correlation`. The trace is nonzero by
`operatorTrace_star_mul_self_pow_ne_zero` at exponent one and scalar
linearity of trace. Finally `kpLinearInfiniteRepresentation_spherical`
provides the vector for the ordinary infinite factor and
`HasArchPowerFactors.linearTensor` identifies its kernel on any such pair.
