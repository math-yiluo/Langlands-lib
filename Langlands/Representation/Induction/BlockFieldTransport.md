# Field pullback of normalized block induction

Let `e` be an isomorphism of algebraic p-adic fields over `ℚ_p` with their
canonical topologies. `Langlands.PadicField.canonicalNormalizedProductInducedFieldEquiv` identifies
the pullback of the normalized block induction over the codomain of `e` with
the normalized induction of the entrywise pullbacks of all its block factors.
The equivalence acts on sections by precomposition with the entrywise matrix
map. The two fields and the block carrier universe are independent.

The equivalence is derived from the actual normalized induction of
`BlockFactors` and the change of groups in `SmoothGroupTransport`. The entries
below the block diagonal vanish on both sides of the field isomorphism, and
the Levi projections extract the same diagonal submatrices before and after
applying `e`. Determinants commute with the entrywise map. The equality
`CanonicalTransport.normalizedAbs_map` gives equality of the residue-normalized
determinant values, hence of the positive half-modulus on the two parabolics.
The two tensor actions then agree on pure tensors, which determine the entire
linear action. The transport of smooth induced functions uses
`Induction.precomposeSmoothInducedGroupEquiv` with the resulting equality of
the two inducing actions.
[Normalized block induction](BlockFactors.md)
[Transport of smooth induction](SmoothGroupTransport.md)
