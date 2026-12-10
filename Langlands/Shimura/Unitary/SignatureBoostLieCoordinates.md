# Lie algebra coordinates for a standard signature boost

`signatureBoostLieCoordinates` identifies the skew submodule for the standard
signature adjoint with a complex rectangular block and two ordinary
skew-Hermitian diagonal blocks. The sizes are the saturated signature
`min n r` and its complement in `n`, so either block may be empty.

The proof reindexes to the split form \(\operatorname{diag}(1,-1)\).
Block multiplication shows that the diagonal blocks are skew-Hermitian and
the lower cross block is the conjugate transpose of the upper one. Taking
these three blocks gives the inverse to `signatureBoostBlockTangent` after
reindexing. Reindexing preserves trace, and
`re_trace_signatureBoostBlockTangent_mul` gives the two diagonal trace terms
and twice the real coordinate pairing on the rectangular block.
