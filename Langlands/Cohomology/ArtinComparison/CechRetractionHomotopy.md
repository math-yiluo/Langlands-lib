# Removing members of a cover from Čech cocycles

This module adds an abstract homotopy to the Čech formalism of `LocalCechExactness`
(cochains `CechCochain P U Z q` of a presheaf of abelian groups `P` for a family of opens `U`
indexed by a linear order, over an open `Z`, with differential `cechDiff`). Write `U_τ` for
`cechOpen U Z τ = U (τ 0) ⊓ ⋯ ⊓ U (τ q) ⊓ Z`.

## Retractions and the homotopy

Fix an index `k`. A `CechRestrictionRetraction P U Z k` consists of additive maps
`R_τ : P(U_τ ∩ U k) → P(U_τ)` for the tuples `τ` not containing `k` (where `U_τ ∩ U k` is
`U_{τ ∪ {k}}`, with `τ ∪ {k}` the tuple `cechInsert k τ` of `CechInsertIndex`) such that

- `retr_res`: `R_τ` is a left inverse of restriction `P(U_τ) → P(U_τ ∩ U k)`;
- `res_retr`: `R_τ` commutes with restriction to any `U_τ' ⊆ U_τ`.

When `U k ⊇ Z` one may take `R_τ` the identity, and the construction below is the usual
contracting homotopy of a cover containing the whole space. In the application
(`ProjectiveSpaceTwistCechRetraction`) `R_τ` takes the regular part of a holomorphic section in
the ratio `X k / X i`.

- `cechRetractionHomotopy R q c` is the cochain of degree `q` with
  `(Hc)(τ) = (-1)ᵖ R_τ(c(τ ∪ {k}))` for `k ∉ τ`, `p = cechPos k τ` the position of `k` in
  `τ ∪ {k}`, and `(Hc)(τ) = 0` for `k ∈ τ` (`cechRetractionHomotopy_apply_of_mem`,
  `cechRetractionHomotopy_apply_of_not_mem`).
- `cechDiff_cechRetractionHomotopy_of_not_mem`: for a cocycle `c` and a tuple `σ` of degree
  `q + 1` not containing `k`, `(δHc)(σ) = c(σ)`. Writing out `(δc)(σ ∪ {k}) = 0`, the term
  deleting `k` is `±c(σ)` restricted to `U_σ ∩ U k`, and the others are, up to sign, the
  restrictions of `c((face σ j) ∪ {k})` (`cechFace_cechInsert_succAbove`). Apply `R_σ`, which
  undoes restriction (`retr_res`) and commutes with it (`res_retr`); the signs are matched by
  `neg_one_pow_cechPos_succAbove`.
- `cechDiff_cechRetractionHomotopy_of_eq`: on a tuple `σ` with `σ p = k`, only the face deleting
  `k` contributes: `(δHc)(σ)` is the restriction to `U_σ` of `R_{face σ p}(c σ)`.

## One step

- `cechRetractionStep R q c = c - δ(Hc)` (`cechRetractionStep_apply`); for every cochain `c` it
  has the same differential as `c` (`cechDiff_cechRetractionStep`, from `δ ∘ δ = 0`), so it is a
  cocycle when `c` is.
- `cechRetractionStep_apply_of_not_mem`: for a cocycle `c` it vanishes on every tuple not
  containing `k`.
- `cechRetractionStep_apply_of_eq`: on a tuple `σ` with `σ p = k` it is
  `c σ - (R_{face σ p}(c σ))|_{U_σ}`.
- `cechRetractionStep_apply_eq_zero`: for a cocycle, it vanishes wherever `c` does.

## Iteration over a finite cover

For `U : Fin (n + 1) → Opens X` and retractions `R k` for every index:

- `cechRetractionIter R q m c` applies the steps for the indices `0, 1, …, m - 1` in this order,
  stopping at the last index `n` when `m > n + 1` (`cechRetractionIter_succ_of_lt`,
  `cechRetractionIter_succ_of_le`). For every cochain `c` the iterate has the same differential
  as `c` (`cechDiff_cechRetractionIter`), so it is a cocycle when `c` is, and it differs from `c`
  by a coboundary (`exists_cechDiff_eq_sub_cechRetractionIter`).
- `cechRetractionIter_apply_eq_zero`: for a cocycle `c`, the iterate vanishes on every tuple that
  misses one of the indices `0, …, min m (n + 1) - 1`: the step for index `k` kills the tuples
  missing `k`, and later steps keep zeros (`cechRetractionStep_apply_eq_zero`), all intermediate
  iterates being cocycles.
- `exists_cechDiff_eq_of_lt`: if `q + 2 < n + 1`, every cocycle of positive degree `q + 1` is a
  coboundary (degree `0` is not covered). A tuple of length `q + 2 < n + 1` misses some index, so the full iterate is zero.

The auxiliary lemmas `mem_cechOpen_iff_range`, `cechOpen_le_of_range_subset`,
`mem_cechOpen_cechInsert`, `cechOpen_cechInsert_le`, `cechOpen_cechInsert_mono`,
`not_mem_range_cechFace_of_eq`, `eq_cechInsert_cechFace_of_eq`, `cechPos_cechFace_of_eq` and
`presheafRes_refl` describe the opens `U_τ` through the entries of `τ` and the effect of inserting
`k`.

## Provenance

The homotopy generalizes the standard contracting homotopy of the Čech complex of a cover that
contains the whole space; the retractions replace the identity maps, and the signs come
directly from the alternating face differential. Removing the members of the cover one at a time
and treating the top degree separately is an abstraction, derived for this Library, of the
Laurent-series computation of Čech cohomology of the structure sheaf of `ℙⁿ(ℂ)` (Serre,
*Géométrie algébrique et géométrie analytique*, n° 13, footnote (4) to Lemme 4; SGA 1,
Exposé XII, proof of Théorème 4.2, case 1), over a ball), with the projection to the nonnegative
part in one variable replaced by an abstract retraction.
