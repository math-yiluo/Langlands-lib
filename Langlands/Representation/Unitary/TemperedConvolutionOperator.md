# Spherical majorization of an integrated operator

Let \(\mu\) be an s-finite left invariant, inversion invariant measure
on a measurable group with measurable multiplication and inversion.
Let \(\pi\) be a unitary Hilbert action with almost everywhere strongly
measurable orbit maps. On a dense complex subspace, suppose the
diagonal matrix coefficients belong to \(L^p(\mu)\) for every \(p>2\).

For an integrable complex weight \(f\), take a measurable \(K\)-bi-invariant
majorant \(F\ge |f|\). Take a measurable nonnegative, inversion invariant
weight \(w\) satisfying the spherical product formula with respect to a
probability measure on \(K\). Assume \(F\) and \(Fw\) have finite integrals,
and assume \(W*W\le Cw\) for some finite \(C\ge0\), where
\(W=(F\circ\mathrm{inv})*F\). Then `temperedConvolutionOperatorBound` gives
\[
\left\|\int_G f(g)\pi(g)\,d\mu(g)\right\|\le\int_G F(g)w(g)\,d\mu(g).
\]

Conjugate inversion on the scalar weight gives the adjoint integrated
operator by inversion invariance and unitarity. The convolution identity
for the integrated action realizes the powers of \(\pi(f)^*\pi(f)\)
by powers of \(f^**f\), where \(f^*(g)=\overline{f(g^{-1})}\).
The absolute values of these convolution powers are bounded by the
corresponding powers of \(W\). The spherical product formula gives
\(\int Ww=(\int Fw)^2\), and `nonnegativeConvolutionPowerMoments`
controls the square integrals of the positive majorants. Applying
`hilbertLpPowerBound` bounds \(\pi(f)^*\pi(f)\) by \(b^2\) for every
positive \(b>\int Fw\). The adjoint norm identity gives the claimed
bound for \(\pi(f)\).
