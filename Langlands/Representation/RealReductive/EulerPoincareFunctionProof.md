# Euler–Poincaré functions from multipliers

`eulerPoincareFunctionReduction` proves `EulerPoincareFunctionReductionStatement R`
with its inner-type hypothesis and the chosen Borel measurable structure on the
top subgroup. The statement assumes the multiplier and Euler–Poincaré principles.

The proof applies `eulerPoincareFunctionCasimirForm` to `traceCasimirForm_spec R`
and `cartanTubeNeighborhood R`. The trace Casimir form supplies the Casimir used
to interpolate over the eigenvalues on the coefficient representation. The
Cartan tube bound places the support inside the prescribed neighbourhood of the
maximal compact subgroup. The extension from irreducibles to finite-length
representations uses trace additivity along subquotients via `hasTraceOn_subquotient`.

The construction and its relation to Labesse (1991), Proposition 12, pp. 615–616,
and Clozel (1991), Proposition 3.7, pp. 114–115, are described in
[EulerPoincareFunctionReductionProof.md](EulerPoincareFunctionReductionProof.md).
