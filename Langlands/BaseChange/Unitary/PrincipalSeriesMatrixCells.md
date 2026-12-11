# Bruhat cells of Borel data realized in products of general linear groups

Let `X : B.MatrixModel n L` be a matrix model of Borel data `B = (M, U, P)` of a group `G` in
`∏_s GL_n(L_s)` (`PrincipalSeriesMatrixBruhat`), with `L_s` fields.

## Lemmas on general linear groups

* `GeneralLinear.inverseTranspose_mem_lowerUnipotent_iff`,
  `inverseTranspose_mem_upperUnipotent_iff`: `g ↦ (gᵀ)⁻¹` exchanges the upper and the lower
  unipotent matrices.
* `isDiag_inv_val`, `isDiag_inverseTranspose_iff`, `inverseTranspose_of_isDiag`: the inverse
  transpose preserves diagonal matrices and is the inverse on them.
* `monomial_conj_mem_iff`: for a subgroup `H` normalized by the diagonal matrices,
  `(d π_σ)⁻¹ g (d π_σ) ∈ H ↔ π_{σ⁻¹} g π_{σ⁻¹}⁻¹ ∈ H`, where `π_σ` is the permutation matrix
  `GeneralLinear.permutation`.
* `PrincipalSeries.inv_mul_map_mem_of_inverts`: if an automorphism `θ` inverts a subgroup `M`
  that contains its centralizer, then `x⁻¹ θ(x) ∈ M` for every `x` normalizing `M`
  (`x⁻¹ θ(x)` centralizes `M`, because `θ(x t⁻¹ x⁻¹) = x t x⁻¹` for `t ∈ M`).

## Cell decomposition

`MatrixModel.exists_cellDecomposition`: let `G` be a topological group, the `L_s` Hausdorff
topological fields, `X.toHom` a topological embedding, and the opposite subgroup `Ū` the
preimage of the lower unipotent elements (`hop`). Suppose (`hfac`) that for `x` normalizing
`M` and `u ∈ U`, whenever `X(u) = a b` in `∏_s GL_n(L_s)` with `a` upper unipotent and
`X(x)⁻¹ a X(x)` upper unipotent, `b` upper unipotent and `X(x)⁻¹ b X(x)` lower unipotent,
then `a` lies in the image of `X`. Then for every `x` normalizing `M` there is a
homeomorphism `e : (U ∩ x U x⁻¹) × (U ∩ x Ū x⁻¹) ≃ U` with `e(a, v) = a v⁻¹`.

Proof. `X(x)` is monomial in each component, `X(x)_s = d_s π_{σ_s}`
(`MatrixModel.isPiMonomial_of_mem_normalizer`). By `monomial_conj_mem_iff`, `g` lies in
`U ∩ x U x⁻¹`, respectively `U ∩ x Ū x⁻¹`, exactly when every `X(g)_s` lies in Shalika's
group `U_w⁺ = U ∩ w⁻¹ U w`, respectively `U_w⁻ = U ∩ w⁻¹ Ū w`, for `w = σ_s⁻¹`
(`GeneralLinear.permutationUnipotentPlus`, `permutationUnipotentMinus`). The factorization
`U_n = U_w⁺ U_w⁻` with continuous inverse (`GeneralLinear.upperUnipotentFactorization`)
splits each `X(u)_s`; by `hfac` the first factor is `X(a(u))` for a unique `a(u) ∈ G`, which
lies in `U ∩ x U x⁻¹`, and `u⁻¹ a(u)` lies in `U ∩ x Ū x⁻¹`. The inverse of `e` is
`u ↦ (a(u), u⁻¹ a(u))`. It is continuous because `X` is an embedding and the factorization
is a homeomorphism, and it is inverse to `e` by the uniqueness of the factorization in each
component.

## Main result

`MatrixModel.jacquetStatement_of_inverseTranspose`: let `G` be nonarchimedean, locally
compact, Hausdorff, second countable and σ-compact with `P \ G` compact, `S` finite, the
`L_s` Hausdorff topological fields, and `X` a matrix model whose realization is a topological
embedding, with `Ū` the preimage of the lower unipotent elements. Suppose a continuous
automorphism `θ` of `G` acts as the inverse transpose in every component, the factorization
hypothesis `hfac` holds, `U` is a limit of compact subgroups and the Levi projection
`P → M` is continuous. Then `B.JacquetStatement` holds.

Proof. The hypotheses of `BorelData.modulus_mul_leviConj_eq_cellModulus_sq` are verified in
the model: diagonal matrices normalize the lower unipotent group, `θ` exchanges `U` and `Ū`
and preserves and inverts `M` by the lemmas above, `x⁻¹ θ(x) ∈ M` by
`inv_mul_map_mem_of_inverts` and `MatrixModel.mem_M_of_mem_centralizer`, `U` has trivial
modulus as a limit of compact subgroups
(`Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups`), and the cell
decomposition is `exists_cellDecomposition`. The resulting modulus identity is the
remaining hypothesis of `BorelData.jacquetStatement_of_matrixModel`.

The statement proved is the filtration of the Jacquet module of an unramified principal
series by Bruhat cells with one-dimensional graded pieces, as in Casselman, *The unramified
principal series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980),
§2, p. 395, which refers to Casselman's notes on admissible representations, §6.3 and
Theorem 6.3.5. The factorization `U = U_w⁺ U_w⁻` is the one used there in the proof of
Proposition 1.3, p. 393.
