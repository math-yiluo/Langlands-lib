# Descent of matrix conjugacy over an infinite field

Let `f : F →+* L` be an embedding of fields with `F` infinite, and let `X`
and `Y` be square matrices over `F` indexed by the same finite type.
`Langlands.LinearAlgebra.exists_units_intertwiner_of_map` proves that an
invertible matrix `Z` over `L` satisfying `X.map f * Z = Z * Y.map f`
gives an invertible matrix `W` over `F` satisfying `X * W = W * Y`.

## Proof

Use `f.toAlgebra` to regard `L` as a vector space over `F` and choose a basis
`b`. For each basis index `r`, let `Z_r` be the matrix over `F` obtained by
taking the `r`-th basis coordinate of each entry of `Z`. Applying that
coordinate to the matrix equality over `L` gives `X * Z_r = Z_r * Y`,
by linearity over `F`.

Let `S` be the union of the supports of the basis representations of the
entries of `Z`. This is a finite set. Over the multivariate polynomial ring
over `F`, form the matrix `M = ∑_{r ∈ S} T_r Z_r`. Evaluation in `L` at
`T_r = b_r` sends `M` to `Z`, by the basis expansion of each entry.
Evaluation commutes with the determinant, so `det M` is a nonzero polynomial.

Since `F` is infinite, `MvPolynomial.funext` implies that some assignment
`T_r = t_r` in `F` has `det M(t) ≠ 0`. The matrix `M(t)` is invertible by
`Matrix.isUnit_iff_isUnit_det`. It satisfies the desired intertwining equality
because it is the `F`-linear combination `∑_{r ∈ S} t_r Z_r`.

## Mathematical context

This proof derives the descent directly from basis expansion and determinant
specialization. For a related uniqueness result for general linear norms using
elementary divisors, see Arthur and Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989),
Chapter 1, Lemma 1.1(i), printed pp. 3–4 (`arthur-clozel-1989-base-change`).
