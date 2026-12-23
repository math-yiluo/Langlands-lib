# Cuspidal columns of a swapped tempered parameter

The proof of Proposition 4.1.3 in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3, §4.1), uses the standard module for the swapped parameter. This module computes the ordinary Langlands labels on both sides of that comparison. It does not compare the actions of the twisting involution.

For a multisegment $M$, `columnLabel` replaces each occurrence of each cuspidal member by the corresponding segment of length one. It is additive and preserves the full cuspidal multiset by `columnLabel_content`. For one segment, reversing the index identifies the increasing list of its members with the decreasing list of centered twists of its midpoint. This gives `columnLabel_singleton` in terms of `memberLabel`.

For a special block of length $m+1$, `ArtinBlock.exists_columns` takes the direct sum of the twists of `X.adjusted 0` by exponents $m/2-i$ for $0\leq i\leq m$. The matrix trace on this sum is the product of the trace on the middle Weil representation and the sum of these powers of the norm. The symmetric power character on the norm diagonal gives the same product. The centered string formula `artinLabel_string` computes the label of this sum.

For a tempered A-representation of positive rank, the Arthur factor acts trivially. Swapping the factors and taking the associated Artin representation therefore evaluates the original Deligne factor on the norm diagonal. `rowLabel_swap_tempered` decomposes the original representation into special blocks and applies the trace sum formula before and after this substitution.

Finally `RowContext.tempered_heads` uses one supercuspidal correspondence obtained from the full correspondence of the row context. For any finite family of positive-dimensional tempered parameters and any given source and swapped rows, it exhibits a multisegment $M$ of center-zero segments with the source as Langlands head and the swapped row as Langlands head for `columnLabel M`. The proof sums the individual labels and applies the head formula for each row. No common parity hypothesis is needed for this ordinary label identity.
