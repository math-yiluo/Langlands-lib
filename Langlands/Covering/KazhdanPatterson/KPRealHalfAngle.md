# Centered real angle integrals at half-integer frequencies

`kpRealCenteredAngleIntegral t u` integrates \((\cos x)^{u-1}\exp(itx)\) over
\([-\pi/2,\pi/2]\). Reflection in zero gives equality at frequencies \(t\) and
\(-t\).

For \(\operatorname{Re}(u)>1\), the integrand is continuous on the closed interval.
At \(t=1/2\), reflection combines the two half-intervals into an integral of
\(2(\cos x)^{u-1}\cos(x/2)\). The increasing change of variable \(y=1-\cos x\)
identifies this with \(\sqrt{2}\,B(1/2,u)\). The beta-gamma identity gives
\(\sqrt{2}\,\Gamma_{\mathbb R}(2u)/\Gamma_{\mathbb R}(1+2u)\) in Deligne's
convention.

The two-step recurrence follows by integrating the derivative of
\((\cos x)^u\exp(i(t+1)x)\). Its endpoint values vanish. Expanding the derivative
with Euler's formula gives \((u+t+1)A(t+2,u)=(u-t-1)A(t,u)\), where \(A(t,u)\)
is the centered integral.

These are elementary identities for the centered version of the real angle
coordinate in `KPRealAngleMellin`. They give the initial value and recurrence
used to compute the Fourier coefficients of the real-place intertwining
integral.
