# Scalar tests on the ambient induced representation

This module derives the analytic implication of compact continuation used in the nonarchimedean reduction of AGIKMS v3, §§2.1–2.3. It treats a single pair of parabolics with common Levi and a `TorusLine` of unramified twists.

`lineSection` is the normalized induced representation at a point of the line. `lineRestriction` identifies its space with the fixed compact picture. Equality of two restrictions is equivalent to pointwise equality on the compact subgroup, even at different parameters. Extending a compact vector at any parameter gives its original values there.

`PairOn.operator_restrict` identifies the restriction of the actual continued operator on an ambient vector with the continued compact operator on its restriction. The proof evaluates `continuedFamily_compact` and cancels the source extension against restriction.

For `PairOn.operator_meromorphic`, suppose the line has one regular value, the source has constant restriction, and a varying target functional is meromorphic on the extensions of each fixed compact vector. A scalar function agreeing with its evaluation on the operator output at regular points in punctured neighborhoods of each parameter in $U$ is meromorphic on $U$. Indeed, apply `TorusLine.test_meromorphic` to the single source restriction at zero and to the functionals composed with extension. Assign the value zero provisionally at the denominator zeros. These zeros are isolated, so the given scalar function has the same punctured germs. No regularity of the value assigned at a zero is needed.
