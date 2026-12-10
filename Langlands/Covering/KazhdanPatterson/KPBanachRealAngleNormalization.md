# Banach-valued real angle normalization

`KPBanachRealAngleNormalizationStatement` gives the real angle calculation
used in the rank-one case of Kazhdan and Patterson, *Metaplectic forms*,
Proposition I.6.1, p. 102, with values in any complex Banach space.
For a continuously differentiable amplitude \(F\) and a parity \(p\),
the normalized transform on \(\operatorname{Re}u>0\) is
\[
\Gamma_{\mathbb R}(nu+p)^{-1}
\int_0^\pi (\sin\theta)^{u-1} F(\theta)\,d\theta.
\]
If \(p=1\), the hypothesis is \(F(0)+F(\pi)=0\). The formula has a
holomorphic continuation to \(\operatorname{Re}u>-1\).

The order-zero angle numerator is holomorphic on this larger half-plane
and equals \(u\) times the integral in the convergence half-plane.
Evaluating the Taylor subtraction at \(u=0\) gives \(F(0)+F(\pi)\).
For even parity the reciprocal gamma factor vanishes at zero and the proof
divides that scalar factor by \(u\) using its divided slope. For odd parity
the proof divides the angle numerator by \(u\) using its Banach-valued
divided slope. These constructions give the same normalized integral in
the convergence half-plane.
