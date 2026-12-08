# Smooth group integrals for regular unitary orbital integrals

For the product \(G\) of signature-unitary groups and the diagonal torus point
\(t_\theta\) from [UnitaryCartan](UnitaryCartan.md),
`torusOrbitGroupIntegral μ f θ` is

\[
I_f(\theta)=\int_G f(g^{-1}t_\theta g)\,d\mu(g).
\]

`centralizerMass_mul_unitary_orbitalIntegral` identifies this group integral
with the quotient orbital integral multiplied by the real value of the
centralizer's total mass. The hypotheses are a test function, pairwise
distinct eigenvalues in each factor, and compatible orbit measures.
The [compact-support theorem](UnitaryRegularOrbital.md) makes the conjugation
pullback a continuous compactly supported function of \(g\). The average over
the centralizer is constant in the subgroup variable. Integrating that
constant gives the mass factor, and the
[Weil formula](../../Analysis/Local/QuotientMeasure.md) gives the identity.

`contDiffOn_torusOrbitGroupIntegral` proves smoothness on any open set of
angles with pairwise distinct eigenvalues in each factor. The group measure
is finite on compact sets. A sufficiently small closed ball about a regular
angle gives a common compact support for the pullbacks. On its interior the
group integral therefore agrees with the integral restricted to this compact
set.

In the restricted integral the integrand is the smooth ambient extension
of \(f\) evaluated at the matrix product of \(g^{-1}\), \(t_\theta\), and \(g\).
The matrices of \(g^{-1}\) and \(g\) vary continuously with \(g\). In the
angle variables the diagonal entries are smooth by the real sine and cosine
formulas for the complex exponential, and matrix multiplication is smooth
entrywise. The derivative in the angle variables is continuous and uniformly
bounded on each compact product of the integration set and a closed ball of
angles. Differentiation under the restricted integral gives the first
derivative. Induction on the differentiability order applies the same
argument to the partial derivative evaluated on each fixed tangent vector.
