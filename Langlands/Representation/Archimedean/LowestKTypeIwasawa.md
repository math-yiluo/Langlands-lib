# The Iwasawa decomposition of a lower unipotent rank-one matrix

Module: `Langlands.Representation.Archimedean.LowestKTypeIwasawa`, namespace
`Langlands.Archimedean.LowestKType`.

Matrices are `n × n` complex matrices indexed by `Fin n`, and `E_ab = Matrix.single a b 1`.
`Matrix.transvection a b x = 1 + x E_ab`.

## Definitions

* `rho z = ρ = √(1 + |z|²)` for `z ∈ ℂ`; `rho_pos`, `rho_sq` (`ρ² = 1 + z z̄`), `rho_ne_zero`.
* `kap i j z = κ(z) = 1 + (ρ⁻¹ - 1)(E_ii + E_jj) - (z̄/ρ) E_ij + (z/ρ) E_ji`. On the rows and
  columns `i, j` it is the matrix `ρ⁻¹ [[1, -z̄], [z, 1]]`, and it is the identity elsewhere
  (`kap_apply`, `kap_apply_of_ne`).
* `diagFactor i j z = D`: diagonal, with `ρ⁻¹` at `i`, `ρ` at `j` and `1` elsewhere.
* `upperFactor p q z = 1 + (ρ - 1) E_pp + (ρ⁻¹ - 1) E_qq - (z̄/ρ) E_pq` (`upperFactor_apply`).
* `wZero n = w₀`: the permutation matrix of the reversal `Fin.revPerm`.

## Results

* `transvection_eq_iwasawa` (Iwasawa decomposition): for `i ≠ j`,
  `1 + z E_ji = D · (1 + z̄ E_ij) · κ(z)`.
* `kap_mul_star`, `kap_mem_unitaryGroup`: `κ(z) κ(z)ᴴ = 1`, so `κ(z) ∈ U(n)`.
* `permMatrix_mul_kap_mul`: `P_σ κ_{i,j}(z) P_σ⁻¹ = κ_{σ⁻¹ i, σ⁻¹ j}(z)` for the permutation
  matrix `P_σ` (with `permMatrix_mul_apply'` and `mul_permMatrix_symm_apply` for the entries).
* `kap_eq_upperFactor_mul`: for `p ≠ q`, `κ_{p,q}(z) = upperFactor p q z · (1 + z E_qp)`.
* `kap_swap`, `rho_neg_conj`: `κ_{p,q}(z) = κ_{q,p}(-z̄)` and `ρ(-z̄) = ρ(z)`.
* `upperFactor_isUpperTriangular` (for `p < q`) and `upperFactor_diag`: the diagonal of the
  upper factor is `ρ` at `p`, `ρ⁻¹` at `q` and `1` elsewhere.
* `wZero_mul_self` (`w₀² = 1`) and `wZero_conj_transvection`:
  `w₀ (1 + x E_ab) w₀ = 1 + x E_{rev a, rev b}`.
* `transvection_isUpperTriangular`, `rightChar_transvection`: for `a < b`, `1 + x E_ab` is upper
  triangular. For `a ≠ b`, the right character of the minor monomial takes the value `1` at
  `1 + x E_ab`.
* `prod_upperFactor_diag`:
  `∏_i (upperFactor p q z)_{ii}^{minorWeight c e i} = ρ^{w_p} (ρ⁻¹)^{w_q}`, with
  `w = minorWeight c e`.
* `minorMonomial_kap_mul_wZero`: for `p < q`,
  `M(κ_{p,q}(z) w₀) = ρ^{w_p} (ρ⁻¹)^{w_q} M(w₀)`, for `M = minorMonomial c e`.

## Proof

* `transvection_eq_iwasawa`, `kap_mul_star`, `kap_eq_upperFactor_mul`, `kap_swap`: entrywise
  computations. The cases are split by whether the row and column indices are `i`, `j` or
  neither. They reduce to `ρ² = 1 + z z̄` on the `2 × 2` block. For instance
  `[[ρ, -z̄/ρ], [0, ρ⁻¹]] · [[1, 0], [z, 1]] = ρ⁻¹ [[1, -z̄], [z, 1]]`, because
  `ρ - |z|²/ρ = ρ⁻¹`.
* `minorMonomial_kap_mul_wZero`: by `kap_eq_upperFactor_mul` and `wZero_conj_transvection`,
  `κ_{p,q}(z) w₀ = B · w₀ · (1 + z E_{rev q, rev p})`, with `B = upperFactor p q z` upper
  triangular. Since `p < q` gives `rev q < rev p`, the last factor is upper unitriangular.
  * The minor monomial is covariant on the left under upper triangular matrices by the weights
    `minorWeight` (the Library's `minorMonomial_upper_mul`), which gives the factor
    `prod_upperFactor_diag`.
  * It is covariant on the right by `rightChar`, which is `1` on the unitriangular factor
    (`rightChar_transvection`).

## Provenance

The decomposition `G = A N K` of `GL_n(ℂ)` restricted to the copy of `SL_2(ℂ)` in the rows and
columns `i, j` is the Iwasawa decomposition. The explicit factors are derived by a direct
`2 × 2` computation; no literature statement is claimed.
