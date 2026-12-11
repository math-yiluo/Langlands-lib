# The modulus identity of intertwining radicals in matrix models

## Matrix models

Let `B` be Borel data `(M, U, P)` with opposite subgroup `Ū` of a topological group `G`, and
`X : B.MatrixModel n L` a matrix model (`G → ∏_s GL_n(L_s)` injective, `M`, `U`, `P` the
preimages of the diagonal, upper unipotent and upper triangular elements).

* `BorelData.decomposition_projection_eq`: the Levi projection of the semidirect
  decomposition `P = M ⋉ U` (`B.decomposition`) agrees with the Levi part of the factorization
  `p = u m` of the triple `B.borel`. For `p = u m`, `m⁻¹ p = m⁻¹ u m ∈ U`.
* `MatrixModel.le_normalizer_opposite`: if `Ū` is the preimage of the lower unipotent
  elements, then `M` normalizes `Ū` (conjugating a lower unipotent matrix by a diagonal one).
* `MatrixModel.halfModulus_leviConj_mul_radicalModulus_of_inverseTranspose`: under the
  hypotheses of `jacquetStatement_of_inverseTranspose` (the model is a topological embedding,
  `Ū` is the preimage of the lower unipotent elements, a continuous automorphism `θ` of `G`
  acts as the inverse transpose, the factors of the Bruhat-cell factorizations of elements of
  `U` come from `G`, and `U` is a limit of compact subgroups), for every Weyl representative
  `n` and every `m ∈ M`
  `δ_B^{1/2}(n⁻¹ m n) · δ_{U ∩ n Ū n⁻¹}(m) = δ_B^{1/2}(m)`.
  The proof derives the hypotheses of `halfModulus_leviConj_mul_radicalModulus` (module
  `PrincipalSeriesIntertwiningCovariance`) from `θ` as in `jacquetStatement_of_inverseTranspose`:
  `θ` exchanges `U` and `Ū`, preserves `M`, inverts `M`, and `x⁻¹ θ(x) ∈ M` for `x`
  normalizing `M`; the cell decomposition is `MatrixModel.exists_cellDecomposition` and the
  unimodularity of `U` follows from its being a limit of compact subgroups.

## The similitude group

Let `C` be a similitude model over `S` with `2` a unit in `S`, and `C.principalSeriesBorel`
its principal-series Borel data (diagonal torus `C.T`, upper unipotent radical `C.N`,
hyperspecial level `C.K`, opposite radical `C.oppositeRadical`).

* `principalSeriesBorel_le_normalizer_opposite`: the torus normalizes the opposite radical.
* `principalSeriesBorel_halfModulus_leviConj_mul_radicalModulus`: the modulus identity above
  for every Weyl representative, from the matrix model `C.principalSeriesMatrixModel` and the
  inverse-transpose automorphism `C.inverseTransposeContinuousAut`, with the data used for
  `principalSeriesBorel_jacquetStatement`.
* `principalSeriesBorel_isIwasawa`: the Borel data satisfy `IsIwasawa`. Every `g` is `p k`
  with `p` in the Borel and `k ∈ C.K` (`exists_mul_mem_B`), and if `p ∈ B ∩ K` then its torus
  part is in `K`: the torus part has the diagonal of `p` as components
  (`MatrixModel.toHom_projection_val`, `toHom_projection_inv_val`), and the diagonal entries of
  an integral matrix with integral inverse, and of that inverse, are integral.
