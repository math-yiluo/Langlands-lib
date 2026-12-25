# Inversion at the transverse identity

`fibreFourier` proves `FibreFourierStatement`, the inversion step on
pp. 1184–1185 of Mœglin–Waldspurger X.4.2. As on the statement's page,
$G_l$ is `FibreFourier.partialCoeff μ e (F l)` and $H_l$ is
`FibreFourier.full μ e ν χ (F l)`.

`FibreFourier.full_eq` multiplies the weighted joint integrand by a
measurable phase of norm one and applies Fubini, integrating over the
inducing twists first. This identifies $H_l$ with the transverse transform
of $G_l$. Joint integrability also gives integrability of $G_l$.

`restrict_of_inversion` expands the restricted character and distributes
its contour weight over the finite sum. For each contributing index,
restriction integrability allows this sum to pass through the integral,
and inversion gives $G_l(a)=\int H_l\,d\rho$. Terms with zero weight are
identically zero before integration and require none of these hypotheses.

For real fibres, `WeightedReal.heightCoefficient` agrees with Mathlib's
Fourier transform. Use `Integrable.fourierInv_fourier_eq` at the continuity
point zero. The inverse kernel there is one. In lattice coordinates the
transform is `torusFourierCoeff`. Counting integrability gives absolute
summability, so `hasSum_torusFourierCoeff_mul_conj_of_isProbabilityMeasure`
applies at the torus identity. Every character there equals one, and the
sum agrees with the counting integral by `integral_countable`.
