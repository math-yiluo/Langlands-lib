# Flattening induction in stages with its coefficient map

When a normalized block induction is formed from inner normalized block
inductions, the outer section has values in a tensor of inner functions.
The map on coefficient tensors sends a tensor of inner tensors to the tensor
in the consecutive flattened order. This map uses the dependent tensor
associator and reindexing along `flattenBlockEquiv`. On pure tensors,
`flattenedLeviProductEquiv_symm_apply` identifies the Levi action in the two
orders.

`flattenProductInduction` first forms the pointwise product of the inner
functions via the inverse equivalence in `refinedInductionTensor`. It then
reindexes the coefficients and applies `orderedRefinementInductionEquiv`.
`flattenInnerEvaluation` tensors the evaluations of the inner functions and
regroups their coefficients. The canonical inverse formula on pure tensors
proves that this is the evaluation of the pointwise product with regrouped
coefficients. The outer induction-in-stages formula then gives
`flattenProductInduction_eval`, with the inner evaluation taken at the identity.
The result gives the normalized induction equivalence on the inducing spaces
in Mœglin–Waldspurger, §I.10, p. 639.

[Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989)](https://numdam.org/item/ASENS_1989_4_22_4_605_0/)
