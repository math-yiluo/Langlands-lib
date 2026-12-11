# The real degree-one angle inverse

`KPRealLinearAngleInverseStatement` treats a trigonometric polynomial with
half-turn parity \(\epsilon\) equal to zero or one. The normalized real
rank-one angle value is holomorphic for \(\operatorname{Re}u>-1\). In the
convergence half-plane it agrees with the angle integral multiplied by the
ratio of reciprocal real Tate factors. At opposite rotations and opposite
parameters the values compose to the identity for
\(-1<\operatorname{Re}u<1\).

The real cotangent chart is the rank-one calculation in Kazhdan–Patterson,
*Metaplectic forms* (1984), §I.6. In degree one the calculation uses integral
Fourier modes. `angleIntegral_translate_eq_fourierMultiplier` gives the
lowest-mode Gamma quotient and the phase \(i^\epsilon\). The proof removes
the quotient, then computes each coefficient of the two remaining finite
Fourier multipliers. The generic multipliers at opposite parameters cancel.
The two phases multiply to \((-1)^\epsilon\), and the combined rotation
is a half turn, which supplies the same sign. Fourier reconstruction gives
the identity.

The cotangent substitution and holomorphic uniqueness identify values on a
lifted rotation slice with this Fourier formula. In the degree-one adelic
cover the half turn is the root-power element over the unit coroot at
\(-1\). Its Borel half modulus is one and its inducing value gives the
parity of the real component of the root Hecke character.
