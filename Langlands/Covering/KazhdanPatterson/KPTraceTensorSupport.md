# Normalization forced by a uniform tensor formula

`kpTraceSplitFunctional` integrates a global function along the split factor and takes its central average at the identity of the other factor. It vanishes on the zero function.

`kpTraceTensorSupport` gives an elementary consequence of a product formula for a functional vanishing at zero. Suppose the factors equal one on their levels at almost all indices and that the formula persists after finitely many factors are set to zero, with the same nonzero scalar. The transformed factors then equal one outside a finite set.

For a nonempty index set, set a single factor to zero. At each global argument, the restricted product condition ensures finite multiplicative support of the input factors. Their product therefore vanishes. The formula forces the product of the transformed factors to vanish as well. Since `finprod` returns one for infinite multiplicative support, the transformed family has finite multiplicative support. Restoring the changed factor preserves that property. The empty index set is immediate.

`linearTensor_support` and `restrictedTensor_support` check stability of the local test hypotheses of `exists_kpTrace_linear_tensor` and `exists_kpTrace_cover_tensor` under these changes. The functionals and local transforms in the support lemmas are arbitrary, so the formulas at the identity apply with local transforms given by central averaging at one.
