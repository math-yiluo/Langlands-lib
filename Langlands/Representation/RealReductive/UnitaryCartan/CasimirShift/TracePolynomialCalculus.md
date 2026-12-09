# The trace Casimir on polynomial evaluations

The smooth complex-valued functions on a real normed space form a complex
algebra under pointwise operations. `smoothInvariantDeriv` packages the
real Fréchet derivative in the invariant direction \(MX\) as a complex
algebra derivation. Its image is smooth by
`contDiff_leftInvariantDeriv`, and the ordinary derivative rules give its
linearity and Leibniz rule.

`derivativePair` is the weighted sum of products of two invariant first
derivatives using the same directions and weights as the trace Casimir.
`operator_eval_smooth` identifies the Casimir of a polynomial in smooth
inputs with the sum of its partial derivatives times the Casimir of each
input, plus the sum of its second partial derivatives times the weighted
products on pairs of inputs. The proof applies the algebraic formula
`sum_weighted_derivation_sq_aeval` in the smooth function algebra and then
evaluates at an ambient matrix. The same argument for the first derivative
product gives `derivativePair_eval_smooth`.
