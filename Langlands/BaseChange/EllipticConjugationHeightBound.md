# Heights of elements conjugating into a compact elliptic set

Module `Langlands.BaseChange.EllipticConjugationHeightBound`.

Let `F` be a nonarchimedean local field with residue cardinality `q`, `G = GL_n(F)` with
`0 < n`, and write `‖A‖ = entryNorm F n A` for the largest residue-normalized absolute value of
an entry of a matrix `A`, and `σ = matrixHeight F n`, so `σ(y) = log max(‖y‖, ‖y⁻¹‖)`
(module `Langlands.BaseChange.GeneralLinearSchwartzWeights`).

The module proves a quantitative form of Harish-Chandra's compactness lemma for elliptic
conjugacy classes of `GL_n`: if `x` stays in a compact set of elements with irreducible
characteristic polynomials, the height of `g` is controlled by the height of `g x g⁻¹`,
up to the center. It is the quantitative companion of
`exists_isCompact_conj_entry_le` (module `Langlands.BaseChange.EllipticConjugationCompactness`),
and is used to compare `(1 + σ(g x g⁻¹))^(-r)` with `(1 + σ(g))^(-r)` in the proof of
`EllipticSchwartzOrbitalNearbyFinitenessStatement`.

## Results

- `entryNorm_pow_le`: `‖A^k‖ ≤ ‖A‖^k`.
- `residueNormalizedAbsoluteValue_mulVec_apply_le`: the ultrametric bound
  `|(A v)_i| ≤ a b` when `‖A‖ ≤ a` and all `|v_j| ≤ b`.
- `exists_entryNorm_mul_entryNorm_inv_le_conj`: for a compact set `C ⊆ GL_n(F)` whose elements
  have irreducible characteristic polynomials there is `B ≥ 1` with
  `‖g‖ ‖g⁻¹‖ ≤ B · M^(n-1)`, `M = max(‖g x g⁻¹‖, ‖(g x g⁻¹)⁻¹‖)`, for all `g ∈ G`, `x ∈ C`.
- `max_entryNorm_le_mul_of_mem_degreeWindow`: if `0 ≤ ord(det g) < n` (the set
  `degreeWindow (determinantOrder F n) n 0`), then `max(‖g‖, ‖g⁻¹‖) ≤ q ‖g‖ ‖g⁻¹‖`.
- `exists_matrixHeight_le_conj`: for `C` as above there is `A ≥ 0` with
  `σ(g) ≤ (n - 1) σ(g x g⁻¹) + A` for `g` in the determinant window and `x ∈ C`.
- `exists_one_add_matrixHeight_le_conj`: there is `D ≥ 1` with
  `1 + σ(g) ≤ D (1 + σ(g x g⁻¹))` for the same `g` and `x`.

## Proofs

**Cyclic bases.** For a matrix `A` and a vector `v` let `B(A, v)` be the matrix with columns
`v, A v, …, A^(n-1) v` (`cyclicBasisMatrix`). If the characteristic polynomial of `A` is
irreducible, `B(A, v)` is invertible for `v ≠ 0` (`isUnit_cyclicBasisMatrix_of_irreducible`),
and conjugation gives `B(g x g⁻¹, g v) = g B(x, v)` (`cyclicBasisMatrix_conj`).

**Uniform bound for the inverse.** The set `Sv` of vectors with all `|v_j| ≤ 1` and some
`|v_i| = 1` is compact and avoids `0`, so `S = {(x, v) : x ∈ C, v ∈ Sv}` is a compact set on which
`det B(x, v) ≠ 0`. The entries of `B(x, v)` are continuous, hence bounded on `S`, and
`|det B(x, v)|` is continuous and positive on `S`, hence bounded below by its minimum `δ > 0`.
The adjugate bound `residueNormalizedAbsoluteValue_inv_apply_le` then bounds every entry of
`B(x, v)⁻¹` on `S` by a constant `B` (the private lemma
`exists_entryNorm_cyclicBasisMatrix_inv_le`, which follows the private bound of the same kind in
`Langlands.BaseChange.EllipticConjugationCompactness`).

**Main estimate.** Given `g` and `x ∈ C`, put `y = g x g⁻¹` and choose an entry
`c = (g⁻¹)_{i₀ j}` of `g⁻¹` of largest absolute value, so `‖g⁻¹‖ = |c|` and `c ≠ 0` (because
`1 = ‖g g⁻¹‖ ≤ ‖g‖ ‖g⁻¹‖`). Let `v = c⁻¹ · (column j of g⁻¹)`; then `v ∈ Sv` (its `i₀`-th entry
is `1`) and `g v = c⁻¹ e_j`. Hence
`g = B(y, c⁻¹ e_j) · B(x, v)⁻¹`. The `k`-th column of `B(y, c⁻¹ e_j)` is `c⁻¹ y^k e_j`, whose
entries are at most `|c|⁻¹ ‖y‖^k ≤ |c|⁻¹ M^(n-1)` (as `M ≥ 1` and `k ≤ n - 1`). Therefore
`‖g‖ ≤ |c|⁻¹ M^(n-1) B`, and multiplying by `‖g⁻¹‖ = |c|` gives the estimate.

**Determinant window.** If `k = ord(det g)` satisfies `0 ≤ k < n`, then `|det g| = q^(-k)` by
`fieldNormUnits_zpow` and `|det g⁻¹| = q^k`. Since a determinant is bounded by the `n`-th power
of an entry bound (`residueNormalizedAbsoluteValue_det_le_pow`), `‖g‖^n ≥ q^(-k) ≥ q^(-n)` and
`‖g⁻¹‖^n ≥ q^k ≥ 1`, so `‖g‖ ≥ q⁻¹` and `‖g⁻¹‖ ≥ 1`. Thus `q ‖g‖ ≥ 1` and `q ‖g⁻¹‖ ≥ 1`, which
gives `max(‖g‖, ‖g⁻¹‖) ≤ q ‖g‖ ‖g⁻¹‖`.

**Heights.** Combining the two estimates, for `g` in the window and `x ∈ C`,
`max(‖g‖, ‖g⁻¹‖) ≤ q B M^(n-1)`; taking logarithms gives
`σ(g) ≤ (n - 1) σ(y) + log(q B)` with `A = log(q B) ≥ 0`. Since `σ ≥ 0` and `n ≥ 1`,
`1 + σ(g) ≤ (n + A)(1 + σ(y))`, which is the last result with `D = n + A`.
