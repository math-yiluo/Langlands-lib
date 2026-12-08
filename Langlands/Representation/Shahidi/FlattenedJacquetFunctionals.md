# Tensor functionals in induction in stages

`flattenCoefficientTensor_productFunctional` gives the scalar form of the
tensor regrouping in `flattenCoefficientTensor`. It checks the identities
on pure tensors for regrouping over the dependent sum of the block labels
and reindexing into the flattened order. The product over the dependent
sum is the iterated product over the two label sets.

`flattenInnerEvaluation_productFunctional` composes that identity with
evaluation at the Levi entries. The flattened product of the inducing forms
therefore evaluates a coefficient by applying the inner product forms
after their respective entry evaluations and taking the outer product.
This is the tensor-functional calculation used in normalized induction in
stages, as in Shahidi, *On certain L-functions*, Amer. J. Math. 103
(1981), pp. 338–340.
