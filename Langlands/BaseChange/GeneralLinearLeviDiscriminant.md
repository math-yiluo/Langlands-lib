# The Weyl discriminant of a block-Levi element

Let \(B\) be a block shape of \(n\) with Levi embedding \(m \mapsto \mathrm{lev}(m)\)
(`B.leviEmbedding K`), \(D_G(\gamma)\) the Weyl discriminant `weylDiscriminant`
(the coefficient of \(X^n\) in the characteristic polynomial of
\(\mathrm{Ad}(\gamma) - 1\) on \(\mathfrak{gl}_n\)) and
\(D_{\mathrm{rel}}(m) = \det(1 - \mathrm{Ad}(m)^{-1}; \mathfrak g/\mathfrak m)\)
(`relativeParabolicDiscriminant B K m`), where \(\mathfrak m\) is the block diagonal
Lie subalgebra.

## Statements

**The relative discriminant in coordinates.** Over a field \(K\):

- `relativeLieBasis`: the basis of \(\mathfrak g/\mathfrak m\) given by the elementary
  matrices at the off-block positions (`OffBlockPosition B`);
  `relativeLieBasis_repr`, `relativeLieBasis_apply` describe it.
- `toMatrix_relativeParabolicAdjoint_apply`: in this basis the matrix of
  \(\mathrm{Ad}(m)\) has entry \(\mathrm{lev}(m)_{p_1q_1}\,\mathrm{lev}(m^{-1})_{q_2p_2}\) at
  \((p, q)\).
- `relativeParabolicAdjoint_mul`, `relativeParabolicAdjoint_one`: \(\mathrm{Ad}\) on
  \(\mathfrak g/\mathfrak m\) is multiplicative.
- `relativeParabolicDiscriminant_eq_det`: \(D_{\mathrm{rel}}(m)\) is the determinant of
  \(1\) minus that matrix for \(m^{-1}\).
- `relativeParabolicDiscriminant_conj`: \(D_{\mathrm{rel}}(hxh^{-1}) = D_{\mathrm{rel}}(x)\)
  for \(h, x\) in the Levi.
- `relativeParabolicDiscriminant_diagonalUnits`: if every block of \(m\) is diagonal,
  with \(\mathrm{lev}(m) = \operatorname{diag}(d)\), then
  \(D_{\mathrm{rel}}(m) = \prod_{p} (1 - d_{p_2}/d_{p_1})\) over the off-block positions.
- `map_relativeParabolicDiscriminant`: a ring homomorphism \(\varphi : F \to E\) of
  fields maps \(D_{\mathrm{rel}}(m)\) to \(D_{\mathrm{rel}}(\varphi(m))\).

**Splitting the pairs.** `prod_offDiag_eq_blocks_mul`: a product over the ordered
pairs of distinct coordinates of \(\{1, \dots, n\}\) is the product over the distinct
pairs inside each block times the product over the off-block positions.

**The discriminant identity.**

- `weylDiscriminant_leviEmbedding_of_conj`: if \(h^{-1}\varphi(\mathrm{lev}(m))h\) is
  diagonal over a field \(E\) for some \(h\) in the Levi over \(E\), then
  \[
  D_G(\mathrm{lev}(m)) = \Bigl(\prod_i D_{\mathrm{GL}_{n_i}}(m_i)\Bigr)\,D_{\mathrm{rel}}(m).
  \]
- `weylDiscriminant_leviEmbedding`: the same identity whenever every block \(m_i\) is
  regular semisimple.

This is the factorization of the Weyl discriminant along a Levi subgroup,
\(D_G = D_M \cdot \det(1 - \mathrm{Ad}^{-1}; \mathfrak g/\mathfrak m)\), which underlies
the descent of orbital integrals to Levi subgroups. It holds here as an identity in the
field. The relative factor is the ordinary determinant of Henniart–Lemaire,
*Changement de base et induction automorphe pour \(\mathrm{GL}_n\) en
caractéristique non nulle* (2011), II.4.5, with its orientation.

## The implemented proof

**Coordinates.** The basis is the image of the standard basis of functions on the
off-block positions under `relativeParabolicLieCoordinates`. The matrix entry of
\(\mathrm{Ad}(m)\) at \((p, q)\) is the \((p_1, p_2)\) entry of
\(\mathrm{lev}(m)\,E_{q_1q_2}\,\mathrm{lev}(m)^{-1}\). Multiplicativity follows from that of
`linearAdjoint` on the quotient. Conjugation invariance follows from
\(1 - A(hx^{-1}h^{-1}) = A(h)(1 - A(x^{-1}))A(h^{-1})\) with \(A(h)A(h^{-1}) = 1\). For a
diagonal \(m\) the matrix of \(\mathrm{Ad}(m^{-1})\) is diagonal with entries
\(d_{p_2}/d_{p_1}\), so the determinant is the product. Base change applies
\(\varphi\) entrywise, using `Jacquet.map_leviEmbedding`.

**Splitting.** Write the product over ordered distinct pairs as a double product
with trivial diagonal factors (`Jacquet.prod_offDiag_eq_prod_prod`). Split each
factor according to whether the two coordinates lie in the same block. The same-block
part is reindexed by `B.indexEquiv` into a product over the blocks. The off-block part
is a product over the subtype `OffBlockPosition B`.

**Identity.** Apply the injective \(\varphi\). By
`map_weylDiscriminant_eq_prod_of_conj`, \(\varphi(D_G(\mathrm{lev}(m))) =
\prod_{x \ne z}(1 - d_x/d_z)\). Each block \(h_i^{-1}\varphi(m_i)h_i\) is diagonal
(`Jacquet.conj_block_eq_diagonalUnits`), which gives the block discriminants.
\(\varphi(m) = h\delta h^{-1}\) with \(\delta\) the diagonal blocks, and the base
change, conjugation and diagonal formulas give \(\varphi(D_{\mathrm{rel}}(m)) =
\prod_p (1 - d_{p_2}/d_{p_1})\). The swap \(p \mapsto (p_2, p_1)\) of off-block positions
matches it with the off-block part of the split product.

For regular semisimple blocks, let \(E\) be a splitting field of the characteristic
polynomial of \(\mathrm{lev}(m)\), the product of those of the blocks
(`charpoly_leviEmbedding`). Each block has a separable characteristic polynomial
that splits over \(E\), so `WeylTorus.exists_mul_eq_diagonal_mul` diagonalizes it:
\(q_i m_i q_i^{-1} = \operatorname{diag}(d_i)\). The eigenvalues are nonzero because the
determinant is. Take \(h_i = q_i^{-1}\) and apply the first identity.
