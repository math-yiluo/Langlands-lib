# The Euler-characteristic change on adjoining a Cartier component

For two invertible ideals `I` and `J`, the inclusion `I J ⊆ I`
has zero scheme cut out by `J`. Its cokernel is the restriction
of `I` to that zero scheme, pushed forward to the ambient
scheme. The proof tensors the inclusion by the dual of `I`,
identifies it with the ideal inclusion, and applies the
projection formula to restore the tensor factor.

The kernel-cokernel sequence of the composition
`I J ⊆ I ⊆ 𝒪_X` gives a short exact sequence whose other
terms are the structure modules of `V(I J)` and `V(I)`.
When the three closed subschemes lie in a fixed proper scheme
over a field, full faithfulness of closed pushforward gives the
same sequence there. Its Euler characteristics add, and
affine pushforward computes the cohomology on the respective
closed subschemes. This is the Cartier-divisor step in the
Stacks Project, *Semistable Reduction*, Lemma 11.1 (tag 0CA2).
