# Shifted half-integer Fourier modes in the real angle coordinate

`kpRealHalfAngleMode j` is \(\theta\mapsto\exp(i(j+1/2)\theta)\) for an integer
\(j\). Translation by \(\delta\) in the amplitude and centering the interval
\((0,\pi)\) give the phase \(\exp(i(j+1/2)(\pi/2+\delta))\). The translated
integral is this phase times the centered integral of `KPRealHalfAngle`.

`kpRealHalfAngleModeScalar` multiplies the normalized centered coefficient by
that phase. Reflection covers negative frequencies. The coefficient is
holomorphic for \(\operatorname{Re}(u)>-1/2\) and satisfies the cleared
real gamma-factor equation on \(\operatorname{Re}(u)>1\). Any holomorphic
coefficient on the same normalization half-plane with these values agrees
with it by the identity theorem.

The shifts \(\delta\) and \(-\pi-\delta\) give opposite phases. Their phases
cancel and the product at opposite spectral parameters is two throughout
\(-1/2<\operatorname{Re}(u)<1/2\), by `kpRealHalfAngleScalar_mul_neg`.
In particular this holds for the two shifts \(0\) and \(-\pi\).
