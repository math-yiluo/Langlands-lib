# Antidiagonal forms: isometries, class subspaces and inner coordinates

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointForm`
collects the linear algebra used to conjugate a block diagonal element of a
classical dual group into upper triangular form inside the dual Levi subgroup.
It works with a general antidiagonal `ε`-symmetric bilinear form on `ℂ^d`, the
coordinates of `ℂ^d` carrying "classes" in an additive group `T` (in the
application, the restricted weights of the coordinates), and an isometry `M`
that is block diagonal for the classes in the sense of `Blocks c false M` of
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter`.
The results serve the induction that removes the first and the last coordinate
(the two coordinates paired by the form) at each step; that induction is in
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointTriangular`.
It replaces, by explicit matrices, the use made in Appendix A.6 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3, pp. 151–156) of the
fact that an element of the dual Levi subgroup may be conjugated into a Borel
subgroup of it.

All declarations are in the namespace
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint.AntiForm`. The module
imports `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointModel`, whose
`classSub c γ M` is the block of `M` on the coordinates of class `γ`; `Mat d`
denotes the complex `d × d` matrices.

## The form

* `Signs d` records the coefficients of the form: a function `s : Fin d → ℂ`
  with nonzero values, a sign `ε` with `ε * ε = 1`, and the symmetry
  `s a.rev = ε * s a`.
* `gramOf S` is the Gram matrix, with entry `s a` at `(a, a.rev)` and `0`
  elsewhere (`gramOf_apply`, `gramOf_mulVec`).
* `bil S u v = u ⬝ᵥ (gramOf S *ᵥ v)`; `bil_apply` writes it as
  `∑ i, u i * s i * v i.rev`. It is additive and homogeneous in each variable
  (`bil_add_left`, …, `bil_zero_right`), its values on basis vectors are
  `bil_single_left`, `bil_single_right` and `bil_single_single`
  (`= gramOf S a b`), and `bil_comm` gives `bil S v u = ε * bil S u v`.

## Isometries

* `Iso S M` means `Mᵀ * gramOf S * M = gramOf S`.
  `transpose_mul_gramOf_mul_apply` computes the entries of `Mᵀ * gramOf S * N`
  as values of `bil` on columns, so `iso_iff` states `Iso S M` column by column.
* `bil_mulVec`: an isometry preserves `bil`.
* `iso_one`, `iso_mul`, `iso_inv` (for invertible matrices) and `iso_conj`
  (`g⁻¹ * x * g` for isometries `g`, `x`).

## Class subspaces and determinants

Here `c : Fin d → T` assigns a class to each coordinate.

* `classSpace c γ` is the subspace of vectors supported on the coordinates of
  class `γ` (`mem_classSpace`). `mulVec_mem_classSpace`: a block diagonal matrix
  preserves it; `single_mem_classSpace`: the basis vector `e a` lies in
  `classSpace c (c a)`.
* `bil_eq_zero_of_classSpace`: if `c a.rev = -c a` for all `a`, the form pairs
  `classSpace c γ` with `classSpace c δ` trivially unless `δ = -γ`.
* `det_classSub_mul_neg`: under the same hypothesis, for a block diagonal
  isometry `M` the blocks on the classes `γ` and `-γ` have inverse
  determinants. The proof restricts `Mᵀ * gramOf S * M = gramOf S` to the
  rows of class `γ` and the columns of class `-γ`; reindexing the second block
  by `a ↦ a.rev` gives `Aᵀ D B' = D` with `D` diagonal and invertible.
* `det_eq_det_classSub_zero`: if moreover `γ + γ = 0` implies `γ = 0` in `T`,
  then `det M` equals the determinant of the block of class `0`. The proof
  orders the coordinates by the least coordinate of their class, so that `M` is
  block triangular (`Matrix.BlockTriangular.det`), and pairs the blocks of the
  nonzero classes `γ ≠ -γ` by `Finset.prod_involution` using
  `det_classSub_mul_neg`.

## Signed permutation matrices

* `sperm π σ` is the matrix sending `e j` to `σ j • e (π j)` (`sperm_apply`,
  `sperm_eq`, `sperm_mulVec`); `det_sperm`: its determinant is
  `sign π * ∏ j, σ j`.
* `iso_sperm`: it is an isometry when `π` commutes with `rev` and
  `σ a * σ a.rev * s (π a) = s a`.
* `blocks_sperm`: it is block diagonal when `π` preserves the classes.

## Inner coordinates

For `Fin (d + 2)`, the coordinates `0` and `last` are paired by the form
(`rev_zero`, `rev_last`) and the others are the inner coordinates.

* `inner j = j.castSucc.succ` (value `j + 1`, `inner_val`); `inner_rev`,
  `inner_injective`, `inner_ne_zero`, `inner_ne_last`, `zero_ne_last`, and
  `cases_inner`: every coordinate is `0`, `last` or inner. `sum_inner`,
  `prod_inner` split sums and products accordingly.
* `Signs.inner S` restricts the coefficients to the inner coordinates, and
  `gramOf_inner` identifies the inner block of `gramOf S` with
  `gramOf (Signs.inner S)`.

## Reduction to the inner block

Let `y` be an isometry of `Fin (d + 2)` whose first column is `l • e 0`
(`l ≠ 0`).

* `last_row`: its last row is `l⁻¹ • e last`, by comparing the `(0, j)` entries
  of `yᵀ * gramOf S * y = gramOf S`.
* `iso_submatrix_inner`: the inner block `y.submatrix inner inner` is an
  isometry of `Signs.inner S` (the first column and the last row contribute
  nothing to the inner entries).
* `det_submatrix_inner`: the inner block has the same determinant as `y`,
  by Laplace expansion along the first column and then along the last row.

## Embedding the inner block

* `embed A` acts by `A` on the inner coordinates and as the identity on `0`
  and `last` (`embed_inner_inner`, `embed_zero_left`, `embed_last_left`,
  `embed_inner_zero`, `embed_inner_last`, `embed_col_zero`,
  `embed_submatrix`).
* Products with it: `mul_embed_inner`, `embed_mul_inner`, `embed_mul_zero`,
  `embed_mul_last`, `mul_embed_zero`, `mul_embed_last`; it is multiplicative
  (`embed_mul`, `embed_one`), hence gives the homomorphism of unit groups
  `embedGL` (`embedGL_val`, `embedGL_inv_val`).
* `det_embed`: `det (embed A) = det A`; `iso_embed`: `embed A` is an isometry
  of `S` when `A` is one of `Signs.inner S`; `blocks_embed`: it is block
  diagonal for `c` when `A` is block diagonal for `c ∘ inner`.
* `upper_embed_conj`: if `y` has first column `l • e 0` and last row
  `l⁻¹ • e last`, and `B * y.submatrix inner inner * A` is upper triangular,
  then so is `embed B * y * embed A`.
