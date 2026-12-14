# Rescaling height coordinates in a compact wave packet

Write $f_a(x)=f(ax)$ for `rescaleHeightProfile a f`. Precomposition preserves smoothness, and a nonzero real scale preserves compact support by the homeomorphism of the height space.

For $n$ height coordinates, `compactHeightLaplace_rescale` gives
$$\mathcal L(f_a)(az)=|(a^n)^{-1}|\,\mathcal L(f)(z).$$
The proof applies `Measure.integral_comp_smul` to the transform integrand. The one-coordinate version `heightProfileEval_rescale` rewrites evaluation at an arbitrary parameter for nonzero $a$. Since the shifted spectral parameter is real linear in the shift and frequency together, the same Jacobian applies to `compactHeightSpectralCoefficient` when both arguments are rescaled.

For a spectral chart $e$ and a nonzero real $a$, `IsIwasawaCompact.compactHeightWavePacket_rescale` identifies the packet with data $(e,a\sigma,f_a)$ with the packet with data $(ae,\sigma,f)$. Rescaling the integration frequency in the defining shifted Eisenstein integral gives the same Jacobian as for the profile coefficient, so it cancels. The equality holds pointwise with the integral convention of `compactHeightWavePacket`. It is a change of variables and supplies no convergence assertion.
