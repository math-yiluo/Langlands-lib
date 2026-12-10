# Fourier coefficients for the real double rotation circle

`KPRealRotationCircle` is \(\mathbb R/4\pi\mathbb Z\). Its continuous functions
carry the supremum norm. `kpRealRotationFourierCoeff` bundles the coefficient
against the inverse Fourier character as a continuous linear map. Haar
probability measure and the unit norm of the character give an operator norm
bound of one.

Haar translation invariance gives the character factor for translating an
amplitude. At odd index \(2j+1\), the character in the real angle coordinate
is `kpRealHalfAngleMode j`. At even index the character takes the value one
on the shift by \(2\pi\). An amplitude which changes sign under this shift
therefore has zero even coefficients.

If two continuous amplitudes have equal coefficients, their difference
has the zero Fourier series. Mathlib's uniform convergence theorem for
summable Fourier coefficients makes their difference zero.
