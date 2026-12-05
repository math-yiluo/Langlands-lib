# Signed Weyl representatives for block permutations

Write \(s_\tau(i)=(-1)^{d_i(\tau)}\) for the diagonal sign in the Tits
lift of a coordinate permutation \(\tau\). Here \(d_i(\tau)\) counts the
inversions whose original smaller coordinate is \(i\).
`titsLift_conj_entry` computes entry \((\tau i,\tau j)\) after conjugation
as \(s_\tau(i)g_{ij}s_\tau(j)\). The proof separates permutation
conjugation from multiplication on both sides by the diagonal sign
matrix.

For a block reordering, the relative order inside each block is
preserved. A coordinate in another block therefore contributes to the
inversion count for every coordinate in the given block or for none of
them. `titsExponent_blockPermutation_index_eq` proves this by comparing
the finite sets of contributing coordinates. The two signs are equal
on each diagonal block and their product is one.
`weylRepresentative_conj_leviEmbedding` thus identifies Weyl conjugation
of an embedded Levi element with reordering its Levi factors.

`titsLift_mem_integralSubgroup` checks that the permutation and sign
matrices have entries in a given subring, as do their inverses. Taking the
subring of integers gives `weylRepresentative_mem_maximalCompact`.

## Inverse block reordering

Reordering the blocks by the inverse restores the shape and the
coordinate numbering. The representative for the reverse reordering is
the Tits lift of the inverse coordinate permutation.
`titsLift_symm_mul_val` computes the matrix of the reverse lift times
the original lift. It is diagonal, with entry
\(s_{\tau^{-1}}(\tau i)s_\tau(i)\) at coordinate \(i\).
`weylRepresentative_reverse_mul_self` follows because both sign
factors square to one.

## Provenance

These are consequences of the Tits lift in
`Langlands.Representation.NormalizedIntertwining.Basic`. The proofs use
the block coordinate formulas in
`Langlands.Representation.CuspidalSupport.BlockPermutation` and the
permutation matrix entry formulas in `Langlands.Group.GL.Maps`.
