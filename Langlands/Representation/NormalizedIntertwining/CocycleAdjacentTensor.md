# Evaluation in the adjacent tensor model

For the refinement that places two adjacent blocks in a single Levi factor,
`adjacentTensorStagesEquiv` writes normalized induction as outer induction of
the tensor product of inner inductions. The factors retain their rank
transports through the ordered block coordinates.

The canonical inverse evaluates each factor of a pure tensor at its Levi
component. Linearity extends this calculation to every tensor.
`adjacentTensorStages_inner_eval_map` combines the resulting evaluation map
with the pointwise transport `adjacentTensorRegroup`.

`adjacentTensorStages_eval_inversionPoint_map` applies the evaluation formula
to the adjacent integration point, where the outer half-modulus is one.

The two merged refinements are rank transports of the standard two-block
shapes, with sizes in the original and swapped order, respectively. The
shape equalities use the formulas for the two consecutive inner labels.
