# Matrices for Matsumoto's construction

The module `Langlands.Covering.KazhdanPatterson.MatsumotoMatrices` relates the Weyl set to
matrices in `GeneralLinear (m + 1) F`.

* `nmat σ = monomialRepresentative σ (colSign σ)` is the signed permutation matrix `N_σ`, and
  `phi w = monomialRepresentative w.2 (colScal w)` is the monomial matrix `diag(h) N_σ` of a point
  `w = (h, σ)` of the Weyl set.
* `phi_lmul`, `phi_rmul`, `phi_lrefl`, `phi_rrefl`: the operations of the Weyl set model left and
  right multiplication by `diag(k)` and by `N_{s_i}`. The last two rest on the sign identities
  `lrefl_sign` and `rrefl_sign`, derived from `colSign_simpleSwap_mul` and
  `colSign_mul_simpleSwap`.
* `monomial_conj_apply`, `monomial_inv_conj_apply`: entries of `m M m⁻¹` and `m⁻¹ M m` for a
  monomial matrix `m`.
* Entry formulas for transvections `transvectionUnit a b _ z` (`transvectionUnit_apply`,
  `mul_transvectionUnit_apply`, `transvectionUnit_mul_apply`, `transvectionUnit_adjacent`), their
  membership in the upper unipotent group for `a < b` (`transvectionUnit_mem`) and
  `nmat_simpleSwap_apply`: the block of `N_{s_i}` in rows and columns `i, i + 1` is
  `[[0, -1], [1, 0]]`, which is `m_α(-1) = m_α(1)⁻¹` in Milnor's notation (§12, printed p. 114,
  PDF p. 118).
* `nmat_conj_mem`, `nmat_inv_conj_mem`: conjugation by `N_i` (resp. `N_j⁻¹`) keeps an upper
  unipotent matrix upper unipotent when its superdiagonal entry at the root vanishes, and the
  conjugate has entry zero there.
* `nmat_mul_transvectionUnit`: `N_α e_α(u) = e_α(-u⁻¹) d_α(u⁻¹) e_{-α}(u⁻¹)`, and
  `transvectionUnit_mul_nmat`: `e_β(v) N_β = e_{-β}(v⁻¹) d_β(v) e_β(-v⁻¹)`, for a simple root and
  a unit `u` or `v`, where `d_α(t)` is the diagonal matrix with `t`, `t⁻¹` in the two positions.

These are the matrix identities used in the proof of Lemma 12.7 of J. Milnor,
*Introduction to Algebraic K-Theory* (1971), printed pp. 114–115 (PDF pp. 118–119), source ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`, written for `GL_{m+1}`
and the signed matrices `N_σ`.
