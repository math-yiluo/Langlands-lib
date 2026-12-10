# Amplitudes on the real double rotation circle

`kpRealRotationAmplitude` descends a continuous complex-valued function on
\(\mathbb R\) with antiperiod \(2\pi\) to `KPRealRotationCircle`, the additive
circle of period \(4\pi\). Its pullback is the original function, and
translation by \(2\pi\) negates the descended amplitude.

Applying antiperiodicity twice gives periodicity with period \(4\pi\).
The quotient lift by \(\mathbb Z\cdot 4\pi\) is continuous by the quotient
topology. Its translation law follows by evaluating at real representatives.

For a genuine function \(f\) and an additive rotation lift \(k\),
`isGenuine_coveredRealRotation_antiperiodic` supplies the antiperiodicity
of \(t\mapsto f(k(t)g)\) when \(k(2\pi)\) is a coefficient element on which
the coefficient character takes value \(-1\). The additive law moves that
coefficient to the left, where the genuine transformation law applies.
