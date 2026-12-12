# Reduction of the index function to its traces

`Langlands.RealReductive.indexFunctionReduction` proves
`IndexFunctionReductionStatement`. The proof applies
`indexFunctionReductionOfDensity` to `indexDensity_trace_mul_det` at the
coefficient universe \(w_2\). The density theorem supplies the trace and
determinant formula, continuity for continuous matrix coefficients, conjugation
invariance and \(K\)-finiteness. The reduction of the orbital identities using
these properties is proved in `IndexFunctionReductionOfDensityProof`.
