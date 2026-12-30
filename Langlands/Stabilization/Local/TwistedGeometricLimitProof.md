# Uniform perturbation estimates for a finite geometric presentation

[`twistedGeometricLimit`](TwistedGeometricLimitProof.lean) proves
[`TwistedGeometricLimitStatement`](TwistedGeometricLimit.md). It uses the
linear extension of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, p. 196, and the compact recursion and
support property of vol. 2, VIII.1.9(1)–(2), pp. 954–955.

## The limit for fixed coefficients

Fix the level \(g\) and test class \(x\). Under `Presentation` and the
point laws, [`twistedGeometric`](TwistedGeometricProof.md) gives a compact
set \(\Omega\) for this pair, before any representatives, finite set or
perturbations are chosen. It also identifies the compact functional on
each generator with the compact point row \(I_p\) evaluated at \(g,x\).
Linearity therefore gives
\[
  P.\mathrm{compact}(S,g,P.\mathrm{combine}(a),x)
    = \sum_{p\in\operatorname{supp}(a)} a_p I_p .
\]
The generator uses the bottom Levi's square root of the semisimple
discriminant and neutral centralizer quotient measure. `PointMeasures`
transports the centralizer Haar measures to the ambient levels and
requires agreement of the bottom orbital integrals. The geometric input
carries the dual Levi Haar line, and the test carries the ambient Haar
line. The approximations keep the source character and the square roots
of the perturbed ambient semisimple discriminants.

Choose representatives and a finite set \(K\). Apply
[`twistedFaceLimit`](TwistedFaceLimitProof.md) with the assumed
`Weighted.ModifiedDistributionLaws` at each \(p\in K\) on the common
filter. Write \(A_p\) for the point approximation and \(E_p\) for its
sum of absolute powers. For fixed \(a\) supported in \(K\), finite
summation gives
\[
  E_a=\sum_p |a_p|E_p\longrightarrow 0,\qquad
  A_a=\sum_p a_p A_p\longrightarrow \sum_p a_p I_p.
\]
Consequently the limiting value depends only on the distribution
represented by \(a\) and the test class, for the fixed compact system
and level.

## One bound for all coefficients

Choose positive constants \(c_p\) on \(K\) for the point inequalities
\(|I_p-A_p|\le c_p E_p\). Intersect the finitely many eventual conditions
before choosing \(a\). Then \(C=1+\sum_{p\in K}c_p\) dominates every
\(c_p\) on \(K\) and is positive even if \(K\) is empty. Simultaneously
for all coefficients supported in \(K\), the triangle inequality gives
\[
  \left|\sum_p a_p I_p-A_a\right|
    \le \sum_p |a_p| c_p E_p \le C E_a .
\]
If a set carrying `P.combine a` misses the twisted conjugacy saturation
of \(\Omega\), the support property makes the limiting functional zero.
This gives \(|A_a|\le C E_a\) with the same constant. The bound allows
varying coefficients. To deduce vanishing error from it in that case,
one needs \(E_a\) to tend to zero.
