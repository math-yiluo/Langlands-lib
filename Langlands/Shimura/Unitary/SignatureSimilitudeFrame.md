# Normalized eigenframes of semisimple signature similitudes

Module `Langlands.Shimura.Unitary.SignatureSimilitudeFrame`.

Let `J = signatureMatrix n r` be the diagonal Hermitian form with entry `1` at
indices below `r` and `-1` at the remaining indices. The condition `n ≤ r + 1`
allows at most one negative square. This is the situation of the unitary
similitude groups of signature `(n - 1, 1)` and `(n, 0)` at the real places of
the Harris group. A matrix `A` is a
*similitude* with multiplier `c ≠ 0` when `Aᴴ J A = c J`; this is equivalent to the
Library's convention `A * signatureAdjoint n r A = c` (theorem
`conjTranspose_mul_signature_mul_of_similitude` from `SignatureCentralizerTraceForm`).

The module classifies, up to the unitary group of `J`, the semisimple similitudes
that have an eigenvalue `z` with `|z|² ≠ c` (or any semisimple similitude when `J` is
positive definite), by their eigenvalues. This is standard linear algebra of Hermitian forms;
it is the matrix input to the fact that, in the Harris group, a stable conjugacy class
of non-elliptic semisimple points is a single real conjugacy class, and to the
description of the centralizer of such a point. The proofs below are self-contained.

## Contents

### Pairing rule and the Witt index bound

- `frameGram_eq_zero`: if `A U = U diag(d)` (the columns of `U` are eigenvectors) and
  `Aᴴ J A = c J`, then the Gram matrix `Uᴴ J U` vanishes at `(i, j)` unless
  `conj(d i) * d j = c`. Proof: `diag(d)ᴴ (Uᴴ J U) diag(d) = c (Uᴴ J U)`, compared entrywise.
- `re_signatureForm`, `re_signatureForm_pos`: the real part of `xᴴ J x` is
  `∑_{k<r} |x_k|² - ∑_{k≥r} |x_k|²`, positive when `x ≠ 0` vanishes beyond `r`.
- `false_of_nonpositive_orthogonal_pair` (with `n ≤ r + 1`): there are no two linearly
  independent, mutually orthogonal vectors on which the form is `≤ 0`. Proof: a linear
  combination of them with last coordinate zero is nonzero, so the form is positive on
  it, while orthogonality makes the form on it a nonpositive combination.

### Eigenframes

- `exists_eigenframe_of_isSemisimple`: a semisimple complex matrix has an invertible
  matrix `U` of eigenvectors, `A U = U diag(d)` (from the Library's
  `exists_eigenbasis_of_isSemisimple`).
- `exists_unit_conjTranspose_mul_mul_eq_one`: a positive definite Hermitian `G` has an
  invertible `R` with `Rᴴ G R = 1` that commutes with every matrix commuting with `G`.
  `R` is the inverse square root `V diag(λ^{-1/2}) Vᴴ` built from Mathlib's spectral
  theorem `Matrix.IsHermitian.spectral_theorem` (`G = V diag(λ) Vᴴ`, all `λ_i > 0`).
  If `X` commutes with `G`, then `Y = Vᴴ X V` commutes with `diag(λ)`, so `Y i j ≠ 0`
  only where `λ_i = λ_j`; hence `Y` commutes with `diag(λ^{-1/2})` and `X` with `R`.

### Structure of an eigenframe

Fix a similitude `A` with multiplier `c ≠ 0`, an eigenframe `A U = U diag(d)` and
`G = Uᴴ J U`. Call an index `i` *self-paired* when `|d i|² = c`.

- `gram_self_eq_zero`: `G i i = 0` when `i` is not self-paired.
- `gram_eq_zero_of_mixed`: `G i j = G j i = 0` when `i` is self-paired and `j` is not.
- `exists_hyperbolic_partner` (with `n ≤ r + 1`): if `i₀` is not self-paired, there is
  exactly one other index `i₁` that is not self-paired; `G i₀ i₁ ≠ 0` and
  `conj(d i₀) * d i₁ = c`. Proof: the row of `G` at `i₀` is nonzero because `G` is
  invertible; a third non-self-paired index would give two isotropic orthogonal
  eigenvectors, contradicting the Witt index bound (`false_of_isotropic_columns`).
- `normSq_eq_of_definite` (with `n ≤ r`): for a positive definite form every index is
  self-paired.
- `gram_re_pos_of_selfPaired`: when the form is positive definite (`n ≤ r`) or some
  index is not self-paired, `G` is positive definite on the span of the self-paired
  coordinates. For the positive definite form, this follows by restriction. In the
  other case a nonpositive vector in the span and an isotropic eigenvector `U e_{i₀}`
  would give two orthogonal vectors with nonpositive form.

### Normalized frames

`similitudeFrameGram c d` is the matrix whose `(i, j)` entry is `1` if `i = j` is
self-paired, `1` if `i ≠ j` are both not self-paired, and `0` otherwise: the identity on
the self-paired indices and a hyperbolic pair on the two others.

- `exists_selfPaired_orthonormal_frame`: under the hypotheses of
  `gram_re_pos_of_selfPaired` there is an eigenframe, with the same eigenvalue list
  `d`, whose Gram matrix is `δ_{ij}` whenever `i` or `j` is self-paired. Proof: with
  `P`, `Q` the diagonal projections on the self-paired and other indices,
  `G = P G P + Q G Q` and `G' = P G P + Q` is positive definite; its inverse square root
  `R` commutes with `P` and with `diag(d)` (because `diag(d)` commutes with `P G P` by
  the pairing rule), and the frame `U R` has `P (Rᴴ G R) = P`.
- `exists_similitudeFrame`: under the same hypotheses, there is an eigenframe with
  eigenvalue list `d` and Gram matrix `similitudeFrameGram c d`. When there is a
  non-self-paired index, rescale the column `i₁` of its hyperbolic partner by
  `(G i₀ i₁)⁻¹`.

### Unitary intertwiners

- `mem_signatureUnitary_of_conjTranspose_mul`: a unit `k` with `kᴴ J k = J` lies in
  `signatureUnitary n r`.
- `mem_signatureUnitary_of_gram_eq`: two frames `U`, `V` with the same Gram matrix give
  `V U⁻¹ ∈ signatureUnitary n r`.
- `conj_mem_signatureUnitary_of_gram`: if `Uᴴ J U = N` and `Xᴴ N X = N` then
  `U X U⁻¹ ∈ signatureUnitary n r`.
- `diagonal_conjTranspose_mul_mul_diagonal`: `diag(w)` preserves `N` when
  `conj(w i) * w j = 1` wherever `N i j ≠ 0`.
- `exists_eq_of_mem_charpoly_roots`: each root of the characteristic polynomial of `A`
  occurs in the eigenvalue list of an eigenframe (from
  `Matrix.C_det_mul_charpoly_of_mul_eq_mul` and `Matrix.charpoly_diagonal`).
- `exists_signatureUnitary_semiconj` (**single class**): let `A`, `B` be similitudes of
  `J` with the same multiplier `c ≠ 0`, `A` semisimple, and `g A = B g` for some
  `g ∈ GL_n(ℂ)`. If `J` is positive definite or some root `z` of the characteristic
  polynomial of `A` has `|z|² ≠ c`, then `k A = B k` for some `k ∈ signatureUnitary n r`.
  An eigenframe `U₀` of `A` gives the eigenframe `g U₀` of `B` with the same eigenvalue
  list; normalize both with `exists_similitudeFrame` to frames `U`, `V` with Gram
  matrix `similitudeFrameGram c d`, and take `k = V U⁻¹`.
