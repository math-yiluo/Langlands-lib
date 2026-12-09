# Joint evaluation of continued intertwining operators at finite level

Fix an inducing character, a finite level, and an output point on the
adelic cover. Suppose the scalar continuations for all inducing sections
have a common holomorphy domain \(U\) and agree with the normalized Borel
intertwining integral in the region of large regularity.
`kpFixedLevelIntertwiningJointEvaluation` is the continuous map on
\(U\) times the fixed-level section model whose value is the continued
intertwining operator evaluated at the output point.

The finite central covering makes the derivative topology a topological
vector space topology. Complete metrizability of the fixed-level model
gives the Baire and sequential hypotheses of
`kpContinuedIntertwiningEvaluation`. That construction supplies continuous
linear forms at each parameter. Scalar holomorphy gives continuity of
these forms in the parameter on each individual section. Since the open
parameter domain is locally compact, `continuous_jointEvaluation` applies
to the family of forms.
