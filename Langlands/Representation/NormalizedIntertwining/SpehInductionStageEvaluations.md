# Evaluation in ordered induction in stages

`orderedRefinementTensorEvaluation` evaluates each inner section at the
identity, tensors the results and applies the inverse of the rank-aware tensor
regrouping. It is the coefficient map for the inverse of
`orderedRefinementTensorInductionEquiv`.

The proof applies `orderedRefinementInductionEquiv_eval` to the outer function
after postcomposing by the inverse equivalence of the inducing actions. The
canonical inverse in `refinedInductionTensor` gives the tensor of inner
evaluations on pure tensors. The extensionality of linear maps out of a finite
tensor product extends the formula to all outer function values.
