# Kronecker test matrices and weight lemmas

Module `Langlands.Group.StarPolarCyclic` (namespace `Langlands.Group.StarPolarCyclic`) contains
the finite-dimensional test representations of a group of complex matrices and the linear algebra
of weights used to find cyclic vectors in them. It contains definitions and lemmas only; the
cyclic-vector theorem itself is `cyclicClaim` in `Langlands.Group.StarPolarCompactCyclic`.

## Test matrices

Let `ι` be a finite index type.

- `doubled X` is the block-diagonal matrix `diag(X, conj X)` on `ι ⊕ ι`, the matrix of the direct
  sum of the standard representation and its complex conjugate. `doubled_one`, `doubled_mul` and
  `doubled_conjTranspose` say that `X ↦ doubled X` is a unital multiplicative map commuting with
  conjugate transpose.
- `testMatrix d X` is the `d`-th Kronecker power of `doubled X`, indexed by words
  `I : Fin d → ι ⊕ ι`; its entries are `testMatrix d X I J = ∏ t, doubled X (I t) (J t)`
  (`testMatrix_apply`). `testMatrix_one`, `testMatrix_mul` and `testMatrix_conjTranspose` give the
  same three properties.
- `testOp d X` is `testMatrix d X` as a continuous linear operator on
  `EuclideanSpace ℂ (Fin d → ι ⊕ ι)`, with `testOp_one`, `testOp_mul` and
  `testOp_conjTranspose : testOp d Xᴴ = (testOp d X).adjoint`.

For a group of matrices, the entries of all `testMatrix d g` are the monomials in the entries of
`g` and their complex conjugates, so they span the polynomial functions in these entries; this is
how these representations serve as the finite-dimensional test representations in the proof of
Knapp's Theorem 8.1 (see `Langlands.Representation.Archimedean.StarPolarIsotypicIdentity`).

## Weights

For `w : ι → ℝ`:

- `letterWeight w` gives both copies of `i` in `ι ⊕ ι` the weight `w i`, and `wordWeight w I` is
  the product of the letter weights of a word `I`; both are positive when `w` is
  (`letterWeight_pos`, `wordWeight_pos`).
- `doubled_diagonal` and `testMatrix_diagonal`: for the real diagonal matrix `diag(w)`,
  `testMatrix d (diag w)` is the diagonal matrix of the word weights.
- `IsWeightUnitriangular f M` (for `f : κ → ℝ`) means: `M i j = 0` when `f i < f j`, and between
  indices of equal weight `M` agrees with the identity matrix.
  `testMatrix_isWeightUnitriangular` says that if `w` is positive and `n` is weight-unitriangular
  for `w`, then `testMatrix d n` is weight-unitriangular for the word weights (positivity is used
  so that a product of letter weights can only keep its value if every factor does).
- `apply_eq_zero_of_commute_diagonal`: a matrix commuting with a real diagonal matrix has zero
  entries between indices of different weights.

## Subspaces of coordinate spaces

On `EuclideanSpace ℂ κ` with `Matrix.toEuclideanCLM`:

- `prod_sub_mem`: a subspace stable under a real diagonal operator `D` is stable under every
  product `∏ (D - a)`.
- `exists_top_weight`: a nonzero subspace `W` stable under `diag(f)` has a largest weight `μ`
  among the coordinates where its vectors are nonzero, and contains a nonzero vector supported on
  the coordinates of weight `μ` (obtained by applying `∏_{a ≠ μ} (D - a)`).
- `unitriangular_fixes_top`: a weight-unitriangular operator stabilizing `W` fixes each vector of
  `W` supported on the largest weight of `W`.
- `commute_preserves_weight`: an operator commuting with the diagonal weight operator maps
  vectors supported on one weight to vectors supported on that weight.

## Provenance

This is derived content. The lemmas are the matrix form of the highest-weight argument in step
(2) of the proof of Theorem 8.1 in A. W. Knapp, *Representation theory of semisimple groups:
an overview based on examples*, Princeton Mathematical Series 36 (1986), printed p. 206 (PDF
p. 220), registered `knapp-1986-representation-theory-semisimple-groups`. There a simultaneous
eigenvector `v₀` for `A N`, where `G = K A N` is an Iwasawa decomposition ("either by Lie's
Theorem or by the theory of the highest weight"), is cyclic under `K` in an irreducible
finite-dimensional representation. Here the role of `A` is played by a positive real
diagonal matrix `D = diag(w)`, the role of `N` by weight-unitriangular matrices, and the eigenvector
by a vector of largest `D`-weight; no Lie theory is used.
