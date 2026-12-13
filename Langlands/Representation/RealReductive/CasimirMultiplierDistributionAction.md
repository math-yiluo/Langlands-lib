# The Casimir multiplier on K-finite distributions

For a Casimir form `B`, a regular two-sided inversion-invariant Haar measure
`μ` and a profile `α`, `casimirMultiplierDistributionAction` is a complex
linear map to bi-K-finite smooth tests. On a component with right compact
Casimir eigenvalue $\lambda$ it is convolution with the Cartan wave kernel
of shift $1-2\lambda$. This definition combines `compactDistributionSumEquiv`
with `shiftedWaveConvolution`. The decomposition also gives the induction
principle `compactDistribution_induction` for additive properties.

Every component has support in the Cartan tube of radius `α.radius`.
The same bound for the sum follows from the support inclusion for addition.
For a test $q$ with $\Omega q=zq$ throughout the tube of radius
$1+(\operatorname{radius}(\alpha)+1)$ the local identity is
$$
\int_G (M_\alpha a)(g) q(g)\,d\mu(g)
 = \widehat\alpha(z)\,(a q)(1).
$$
The proof adds the identities `integral_shiftedWaveConvolution_mul` using
compact support for integrability.

For a Harish-Chandra vector $x$ satisfying the Casimir eigenvalue equation,
`exists_smoothTest_casimir_coefficient` gives a smooth cutoff of
$g\mapsto F(\pi(g)x)$ on a neighborhood of this larger tube. The cutoff agrees
with the coefficient on the multiplier support and near the maximal compact
subgroup. Thus `IsDistributionActionValue` identifies $(a q)(1)$ with $F(y)$
for the given distribution action value $y$. For a Hilbert representation
and Haar integration over the full subgroup, `dual_integratedOperator_eq_integral`
and separation by continuous linear functionals now give
$\pi(M_\alpha a)x=\widehat\alpha(z)y$. The infinitesimal character version
substitutes $z=\chi(\Omega)$.
