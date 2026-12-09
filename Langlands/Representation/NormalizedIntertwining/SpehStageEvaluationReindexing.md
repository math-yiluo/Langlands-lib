# Reindexing the evaluation in stages

An ordered refinement has a bijection from pairs of outer and inner indices
to fine indices, together with a rank equality at each pair. The two
permutations act on the two ends of this bijection. The inner index of a
moved block stays the same. `permutedRefinementLeviEquiv` uses these coordinate
identities on the rank-transported factors, and
`permutedRefinementInnerEquiv` induces that equivalence on each inner block.

`orderedRefinementTensorEvaluation_reindex` shows that inner evaluation at the
identity and flattening commute with the coordinated reorderings. The proof
compares rank-aware regrouping on pure tensors, then uses pointwise evaluation
for the induced inner equivalences. Linear-map extensionality extends the
two calculations to the corresponding tensor products.
