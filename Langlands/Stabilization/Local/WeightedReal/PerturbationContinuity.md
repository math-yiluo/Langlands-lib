# Continuity of convergent real perturbation sums

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue I*,
V.1.3, p. 474, require continuity on smooth tests and use an orbital measure
argument. This statement separates a weaker, purely functional analytic
consequence of the convergence in the formulas of II.1.2(2) and II.1.5(1)
as applied over the reals.

Fix the Levi point, the two Haar measures, the multiplicative character and
`RealJData`. Allow **any** correction family `r`, in particular either family
in `OrbitalIntegral`. For every smooth compactly supported complex test \(f\)
assume both of the following along `regularApproach R a`.

* Eventually every Levi density for \(f\) is integrable on the neutral
  centralizer quotient. The neighborhood may depend on \(f\).
* The corrected sum for \(f\) tends to \(J(f)\).

Then \(J\) is continuous for `testTopology` and is represented by a complex
linear distribution. More explicitly, on each compact subset of a chart
target, tests supported in its inverse image satisfy a bound by a constant
times a maximum of finitely many chart derivative seminorms.

This criterion does not establish the hypotheses, an order-zero bound for
\(J\), or its representation by an absolutely continuous orbital measure.
