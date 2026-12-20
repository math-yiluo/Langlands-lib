# Comparison on a framed affine test

Suppose an affine test has a chosen outer frame. Use a stabilizer chart to identify its centralizer points with split centralizer points over the global functions of the test. Apply the split comparison and transport by the given root datum equivalence. This is an injective homomorphism into the group of fixed points. By `factor_iso_iff` and invariance of the root conditions under transport, its image is exactly the root points. The chart of any root realization has the same image, so `equiv_of_image` identifies the two point groups.

The resulting equivalence satisfies `Agrees`. Given a further test with compatible lift and affine presentation, restrict the chosen split point along `pinnedMap`. Naturality in the ambient group and `pinnedMap_spec` prove the required group identity. The character formula follows from `Evaluation.chart_spec`, `eval_pinned` and naturality of the split comparison.
