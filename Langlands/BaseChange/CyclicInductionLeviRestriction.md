# Restriction of scalars on block Levi subgroups

Module `Langlands.BaseChange.CyclicInductionLeviRestriction`. Let `b` be a basis of `E` over `F`
of length `d`, and `B` a block shape of `m`.

- `scaledBlockShape_index`: the coordinate `finProdFinEquiv (a, k)` of the block `i` of
  `scaledBlockShape B d` is the coordinate `finProdFinEquiv (B.index i a, k)` of `Fin (m d)`. Both
  have value `k + d (Σ_{j<i} m_j + a)` (`finSigmaFinEquiv_apply`, `finProdFinEquiv_apply_val`).
- `restrictionEmbedding_apply_finProd`: the entry of `restrictionEmbedding b m g` at
  `(finProdFinEquiv (i, k), finProdFinEquiv (j, l))` is the `(k, l)` entry of the matrix of
  multiplication by `g_{ij}` in the basis `b`.
- `restrictionEmbedding_leviEmbedding_scaled`: `restrictionEmbedding b m` carries the block
  diagonal element of `GL_m(E)` with blocks `γ_a` to the block diagonal element of
  `GL_{md}(F)`, for the shape `scaledBlockShape B d`, with blocks `restrictionEmbedding b m_a γ_a`
  (`leviRestriction b B hd γ`). The proof compares entries using the two previous lemmas.
- `charpoly_restrictionMatrixAlgHom_congr`: restriction of scalars respects equality of
  characteristic polynomials. By `charpoly_restrictionMatrixAlgHom`, over `E` the characteristic
  polynomial of the restriction is the product of those of the Galois conjugates of the matrix.
- `charpoly_leviEmbedding_mul_unipotent`: multiplying a block diagonal element by an element of
  the block unipotent radical does not change its characteristic polynomial. The product is block
  upper triangular with the same diagonal blocks (`TwistedLocalDescent.charpoly_parabolic`,
  `charpoly_leviEmbedding`).
