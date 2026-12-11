# Trace Casimir terms in the radial evaluation

`traceCasimirRadialRepresentative` takes an adjoint eigenbasis and its trace-dual basis. It keeps the terms with eigenvalue one. A term from an eigenvector `X` of eigenvalue `t ≠ 1` and its dual vector `Y` is replaced by `t / (t - 1)` times the bracket `[X,Y]` in the enveloping algebra.

`envelopingTestAction_twisted` transports the twisted cyclicity of `harishChandraRadialConjugationTrace` through the exponential chart. For a test germ invariant under conjugation, the evaluation of `XY` is `t` times the evaluation of `YX`. Subtracting these evaluations gives the bracket term. Applying the calculation to the dual-basis sum for the trace Casimir proves `envelopingTestAction_traceCasimir_eq_radialRepresentative`. This is the algebraic part of the quadratic radial calculation.
