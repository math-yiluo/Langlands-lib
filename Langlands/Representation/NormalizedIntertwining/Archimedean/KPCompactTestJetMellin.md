# Kazhdan–Patterson rank-one integrals in finite test jets

The right evaluation point is \(B(y)b\), where \(B\) continuously lifts
a smooth archimedean chart on an open subset of a real normed space.
Let \(\eta(y)\) be a smooth cutoff supported inside this open subset and
inside a fixed compact set \(C\). Assume \(B(y)b\) projects into the
standard compact subgroup wherever \(\eta(y)\ne 0\).
`kpRankOneCutoffAmplitude` multiplies the lifted rank-one amplitude by
\(\eta(y)\).

For a smooth inducing section with the prescribed coroot character,
`exists_kpRealRankOneNumerators_in_testJets` gives the real-place
numerator in `compactTestJetSpace C q`. Its holomorphy domain is
\(\operatorname{Re}u>-(N+1)\) for the real rank-one parameter \(u\).
In the convergence half-plane \(\operatorname{Re}u>0\), evaluation at
\(y\) recovers the integral of the real root kernel multiplied by
\(\eta(y)\) and `denominator (N + 1) u`.

For a continuous, archimedean-smooth inducing section,
`exists_kpComplexRankOneNumerators_in_testJets` gives the complex-place
numerator. It is holomorphic where \(\operatorname{Re}(2u)>-(N+1)\)
for the complex rank-one parameter \(u\). In the convergence half-plane,
evaluation recovers the cutoff complex root integral multiplied by
`denominator (N + 1) (2 * u)`.

The product of the lifted charts gives joint smoothness on the open
right chart. The cutoff extends the amplitude smoothly by zero in the
right variable. In the complex case the signed angle lift gives a
jointly smooth amplitude before the arcsine substitution. Taking jets
first and then substituting arcsine preserves continuity in the jet
norm on the entire parameter plane and smoothness on the open radial
strip. The scalar amplitude identities for the two places apply
wherever the cutoff is nonzero and give the evaluation formulas via
the compact test jet numerators.
