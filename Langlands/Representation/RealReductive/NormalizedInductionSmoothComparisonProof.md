# Smooth representatives in normalized Hilbert induction

The proof of `NormalizedInductionSmoothComparisonStatement` starts with
the continuous covariant representatives and their left derivatives from
`InductionContinuousComparison`. The right derivative of \(F_a\) at \(g\)
in direction \(X\) is the left derivative there in direction
\(-\operatorname{Ad}(g)X\), so its value is
\(F_{d\pi(-\operatorname{Ad}(g)X)a}(g)\).

Each adjoint matrix coefficient has right derivative another adjoint
coefficient, by the derivative of adjoint conjugation along an
exponential. The real algebra they generate is closed under right
derivatives by the product rule. Fix a real basis of the Lie algebra.
Expansion of \(-\operatorname{Ad}(g)X\) in this basis expresses the
right derivative of \(F_a\) as a finite sum of adjoint coefficients
times representatives. The product rule therefore makes the real span
of representatives multiplied by that algebra stable under right
derivatives. Iteration gives the continuous derivative family required
by `IsSmoothAlong`.

The continuous representatives are linear and satisfy covariance, so
they now take values in `normalizedInductionSmooth`. The identities for
the compact \(L^2\) class, compact translation and the left derivative
give the three conclusions of the comparison. Knapp,
*Representation Theory of Semisimple Groups* (1986), Chapter VII §1,
printed pp. 168–169, describes the induction norm and left translation.
Proposition 8.22, printed p. 225, uses this realization for the
infinitesimal character calculation.
