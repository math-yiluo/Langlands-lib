# Tensor regrouping under an adjacent swap

Reversing the inner labels of each block in the adjacent refinement acts as
the adjacent transposition on the original labels. The merged block has two
labels and every other block has one.

`adjacentSlotValueSwap` reindexes the inducing tensor in one inner factor.
`adjacentTensorRegroup_swap` identifies overall block reindexing after
regrouping with the tensor product of these slot maps. The proof compares
both linear maps on pure tensors using the ordered refinement coordinates.
