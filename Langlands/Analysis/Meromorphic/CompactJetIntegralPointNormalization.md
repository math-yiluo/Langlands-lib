# Pointwise tests for normalization of a nested jet integral

`HasCompactJetIntegralPointNormalization` concerns an integral in the first
variable of a nested jet of complex-valued functions. Its output is a finite
jet in the remaining variable. For each input jet whose normalized scalar
integral admits a holomorphic continuation at each point of the remaining
variable, the operator evaluates to the normalized Bochner integral on the
convergence set. The operator family is holomorphic in operator norm.

`HasCompactJetIntegralContinuation.normalize_of_point_evaluations` is the
point evaluation case of `normalize_of_separating_tests`. The hypothesis on
the cleared Bochner integral and the conditions on the clearing polynomial
and parameter sets are the same. `compactTestJetEval_separates` shows that
the point evaluations of the output jets separate points. The proof uses
`compactTestJetEval_smul_integral` to move each continuous linear evaluation
through the Bochner integral. This turns the scalar parameter continuation
at a fixed remaining point into the corresponding scalar test.
