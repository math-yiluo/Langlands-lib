# Triangularization of block diagonal elements of classical dual groups

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointTriangular`
proves `triangularizable`: for every Levi datum `L : Levi k n`, every element
`U` of the dual group `group k n` that is block diagonal for the restricted
weights `a ↦ restrict L (weight k n a)` is conjugate to an upper triangular
matrix by an element `h` of `group k n` that is again block diagonal for these
weights. This is the property `Triangularizable L` of
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointAssembly`, the only
input of `classicalAdjointParameter_of_triangularizable`. It is the
matrix form of the step "we may assume `m(u) ∈ T̂`" in the proof in Appendix A.6
of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3, pp. 151–156);
since the element need not be semisimple in general, it is conjugated into the
Borel subgroup of upper triangular matrices of the dual Levi subgroup rather
than into the diagonal torus. The proof uses explicit conjugating matrices and
induction on the dimension, and no structure theory of algebraic groups.

The general results are in the namespace
`Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint.AntiForm`, with the
notation of `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointForm`;
`triangularizable` is in `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint`.
Classes `c : Fin d → T` take values in an additive group `T`, and
`Blocks c false M` says that `M i j ≠ 0` only if `c i = c j`.

## Common lemmas

* `det_inv_mul_det`: `det (g⁻¹) * det g = 1` for `g : GL (Fin d) ℂ`;
  `det_conj`: `det (g⁻¹ * x * g) = det x`.
* `blocks_one`: the identity is block diagonal.
* `eigen_ne_zero`: an eigenvalue of a matrix of nonzero determinant is
  nonzero.
* `conj_col_zero`: if the first column `g *ᵥ e 0` of `g` is an eigenvector of
  `x` with eigenvalue `μ`, then the first column of `g⁻¹ * x * g` is `μ • e 0`.
* `classSpace_ne_bot`: `classSpace c (c a)` contains `e a`, so it is nonzero.

## Isometries of an antidiagonal form

* `blocks_submatrix_inner`: the inner block of a block diagonal matrix is block
  diagonal for the restricted classes `c ∘ inner`.
* `exists_upper`: let `T` have no elements of order two. For every `d`,
  `S : Signs d` and `c` with `c a.rev = -c a`, every block diagonal isometry
  `x` of `S` of determinant one is conjugate, by a block diagonal isometry `h`
  of determinant one, to an upper triangular `h⁻¹ * x * h`.

  The proof is by strong induction on `d`; for `d ≤ 1` every matrix is upper
  triangular and `h = 1`. For `d + 2`, `exists_isotropic_eigen` gives an
  isotropic eigenvector `f` of class `c 0` and `exists_conj_of_isotropic` a
  block diagonal isometry `g` of determinant one with first column `f`. Then
  `y = g⁻¹ * x * g` has first column `μ • e 0` with `μ ≠ 0`
  (`conj_col_zero`, `eigen_ne_zero`), and its last row is `μ⁻¹ • e lastᵀ`
  (`last_row`). Its inner block `y'` is a block diagonal isometry of
  determinant one of `Signs.inner S` with the classes `c ∘ inner`
  (`iso_submatrix_inner`, `det_submatrix_inner`), which again satisfy
  `c a.rev = -c a`. The induction hypothesis gives `h'` for `y'`, and
  `h = g * embedGL h'` works: it is an isometry of determinant one, block
  diagonal (`iso_embed`, `det_embed`, `blocks_embed`), and
  `h⁻¹ * x * h = embed h'⁻¹ * y * embed h'` is upper triangular by
  `upper_embed_conj`.

## Invertible matrices

For the general linear dual groups there is no form, and the induction removes
only the first coordinate.

* `colOf f` is the identity matrix with first column replaced by `f`; it is
  lower triangular of determinant `f 0` (`det_colOf`), its first column is `f`
  (`colOf_col_zero`), and it is block diagonal when `f ∈ classSpace c (c 0)`
  (`blocks_colOf`).
* `exists_conj_linear`: a nonzero `f ∈ classSpace c (c 0)` is the first column
  of an invertible block diagonal matrix: with a coordinate `p` such that
  `f p ≠ 0` (hence `c p = c 0`), the permutation matrix `R` of the
  transposition of `0` and `p` is block diagonal, `R *ᵥ f` has nonzero first
  coordinate, and the matrix is `R⁻¹ * colOf (R *ᵥ f)`.
* `embed1 A` acts by `A` on the coordinates `j.succ` and fixes `e 0`
  (`embed1_zero_zero`, `embed1_zero_succ`, `embed1_succ_zero`,
  `embed1_succ_succ`); it is multiplicative (`embed1_mul`, `embed1_one`) and
  gives the homomorphism `embed1GL` of unit groups (`embed1GL_val`,
  `embed1GL_inv_val`). `blocks_embed1`: `embed1 A` is block diagonal for `c`
  when `A` is block diagonal for `c ∘ Fin.succ`; conversely
  `blocks_submatrix_succ` restricts block diagonality to the block on the
  coordinates `j.succ`.
* `det_of_col_zero`: if the first column of `y` is `l • e 0`, then
  `det y = l * det (y.submatrix Fin.succ Fin.succ)`.
* `upper_embed1_conj`: if the first column of `y` is `l • e 0` and
  `B * y.submatrix Fin.succ Fin.succ * A` is upper triangular, so is
  `embed1 B * y * embed1 A`.
* `exists_upper_linear`: every invertible block diagonal `x` is conjugate, by
  an invertible block diagonal `h`, to an upper triangular `h⁻¹ * x * h`. The
  induction on `d` takes an eigenvector `f` of `x` in `classSpace c (c 0)`
  (`exists_eigen_of_stable`), conjugates by the matrix `g` of
  `exists_conj_linear`, applies the induction hypothesis to the block of
  `y = g⁻¹ * x * g` on the coordinates `j.succ` (of nonzero determinant by
  `det_of_col_zero`), and takes `h = g * embed1GL h'`.

## The classical dual groups

`triangularizable L` applies these results with the classes
`c a = restrict L (weight k n a)` in `Weight n = Lattice n → ℤ`, which has no
elements of order two. If `k` is the linear kind, `group k n` imposes no
condition and `exists_upper_linear` applies to `U` (of nonzero determinant).
Otherwise `U` is an isometry of determinant one of the Gram matrix
`gram k n`, which is `gramOf S` for the signs
`S = ⟨gramSign k n, formSign k, …⟩`; the classes satisfy `c a.rev = -c a` by
`weight_rev` and the additivity of `restrict L`, and `exists_upper` applies.
