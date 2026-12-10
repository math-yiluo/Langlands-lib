# Normalized centered half-integer coefficients

`kpRealHalfAngleScalar k u` gives the normalized centered coefficient of
frequency \(k-1/2\) for \(k\) a natural number. Its first two values are
\(\sqrt{2}\). For each \(k\), the two-step recurrence multiplies by
\((u-k-1/2)/(u+k+1/2)\).

On \(\operatorname{Re}(u)>1\), `KPRealHalfAngle` supplies the two starting
values and the recurrence of the unnormalized integral. Induction therefore
identifies that integral with the coefficient times
\(\Gamma_{\mathbb R}(2u)/\Gamma_{\mathbb R}(1+2u)\).

The denominator of each recurrence factor has positive real part for
\(\operatorname{Re}(u)>-1/2\), so the coefficient is holomorphic there.
On the common strip \(-1/2<\operatorname{Re}(u)<1/2\), the factor at \(-u\) is
the reciprocal of the factor at \(u\). The product of the normalized coefficients
at opposite parameters is thus \((\sqrt{2})^2=2\) by the same two-step induction.
