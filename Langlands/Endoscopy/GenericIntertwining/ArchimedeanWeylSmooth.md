# Smooth tests of Weyl integrals

For a Weyl lift \(w\), a smooth input family \(F_\nu\) and a linear
functional \(L\) on the smooth target at a fixed exponent \(y\),
`smoothTest` evaluates
\[
 A \longmapsto L\bigl(\operatorname{flat}_{w\nu\to y}(A F_\nu)\bigr).
\]
Assume the inducing representation is unitary, the inputs are finite sums
of flat sections with entire scalar coefficients, and \(L\) is continuous
for the smooth induction topology.

On any open set of absolute weight convergence,
`differentiableOn_smoothTest_of_realizes` proves complex differentiability
of this scalar test for a family realizing the quotient integral.
`ArchimedeanIntegral` gives continuity of each operator and
`ArchimedeanWeylHolomorphic` gives differentiability against Hilbert tests.
The Weyl substitution of exponents is continuous complex linear by
`ArchimedeanChamber`. Thus `ArchimedeanSmoothTests` applies to each flat
input, and linearity gives the result for the sums.

For a `Continuation` as in `ArchimedeanWeylContinuation`, the same argument
applied to each numerator proves `Continuation.regular_smooth`. In
particular the denominators already chosen for the operators work
simultaneously for all these scalar tests. The meromorphic exhaustion
theorems now give weak meromorphicity on the full parameter space with the
common open dense domain of definition. They also give meromorphicity on
pullback by admissible entire maps and ordinary one-variable meromorphicity
on admissible complex curves. Admissibility requires that no chosen
denominator vanish identically on the map. These assertions about
continuation take the shifted regularizations as given.
