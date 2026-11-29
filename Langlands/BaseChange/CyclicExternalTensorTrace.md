# The cyclic trace of a product test

`Langlands.BaseChange.cyclicExternalTensorTrace` proves
`CyclicExternalTensorTraceStatement`. Given an admissible representation
of a locally profinite second-countable group, take its external
tensor power, the product Haar measure, and a pure product of local
tests. The trace with the forward cyclic shift equals the ordinary
trace of the ordered convolution of the tests.

The integrated action of the product test is the tensor of the factor
actions. All those actions have images in one finite-dimensional
fixed space. The cyclic tensor trace for a common factorization
computes the twisted trace as the trace of their ordered composition
on that space. The integrated action of the ordered convolution is
the ordered composition of the original operators. Its range lies in
the same fixed space, and restriction commutes with the composition.
Its finite-rank trace therefore has the same value.

The proof derives the integrated character comparison from
`integratedAction_external_tprod`, the convolution multiplication
formula for integrated actions, and `trace_factorized_cyclicTensor`.
The result gives the product-group computation in the split cyclic
character identity.
