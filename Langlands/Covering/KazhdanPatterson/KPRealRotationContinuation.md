# The normalized angle transform on the real double rotation circle

Let \(R=\mathbb R/4\pi\mathbb Z\) and let \(F\in C(R,\mathbb C)\) have a \(C^1\)
pullback to the real angle coordinate. For a shift \(\delta\), the amplitude
at angle \(\theta\) is the function \(x\mapsto F(x+\theta+\delta)\) on \(R\).
The derivative of the real pullback is periodic and descends to a continuous
function on \(R\). Its translates give the derivatives of the amplitude at
each \(x\), and their joint continuity gives a derivative in the supremum
norm by `hasDerivAt_of_compactPointwise`.

Write \(D(z)=1/\Gamma_{\mathbb R}(z)\) and let \(A(u)\) be `angleNumerator 0`
of this amplitude. The endpoint Taylor subtraction makes \(A\) holomorphic
for \(\operatorname{Re}u>-1\). On \(\operatorname{Re}u>0\), it equals \(u\)
times the Bochner integral with weight \((\sin\theta)^{u-1}\) over
\(0<\theta<\pi\). `kpRealRotationNormalizedAngle` is
\[
T_\delta(u)F=\frac{D(2u+2)}{\pi D(1+2u)}A(u).
\]
The denominator is nonzero for \(\operatorname{Re}u>-1/2\), so the transform
is holomorphic there. The recurrence \(D(2u)=uD(2u+2)/\pi\) gives the
cleared gamma-ratio identity on the convergence half-plane.

For \(\operatorname{Re}u>1\) the integrand is continuous on the closed interval
and each continuous Fourier coefficient commutes with the integral. The
translation formula gives the character at \(\theta+\delta\). At odd index
\(2j+1\), this is `kpRealHalfAngleMode j` at that angle. The cleared
gamma-ratio identity and `kpRealHalfAngleModeScalar_spec` identify the odd
coefficient of \(T_\delta(u)F\) as the continued mode scalar times the
coefficient of \(F\). The identity theorem extends this formula to
\(\operatorname{Re}u>-1/2\). The same argument shows that any coefficient
which vanishes on \(F\) vanishes on the transform.

For \(F\) antiperiodic under \(2\pi\), the even coefficients vanish. If the
intermediate amplitude \(T_\delta(u)F\) also has a \(C^1\) real pullback,
then `kpRealRotationNormalizedAngle_opposite` gives
\[
T_{-\pi-\delta}(-u)T_\delta(u)F=2F
\qquad(-1/2<\operatorname{Re}u<1/2).
\]
The two odd-mode scalars multiply to two by
`kpRealHalfAngleModeScalar_mul_opposite`, and the even coefficients on both
sides are zero. Fourier coefficient separation gives equality on \(R\).
