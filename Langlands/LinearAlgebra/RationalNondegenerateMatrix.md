# Rational solutions of linear conditions with nonzero determinant

Let `K / F` be a field extension with `F` infinite, and let `n` be a finite index type. Consider a
family, indexed by `i : ι`, of affine linear conditions on square matrices `A : Matrix n n`, with
coefficients in `F`:

`∑ k, ∑ l, c i k l * A k l = r i`.

The module proves that if some matrix `M` over `K` with `det M ≠ 0` satisfies all of these
conditions (after mapping the coefficients to `K`), then some matrix `A` over `F` with
`det A ≠ 0` satisfies them as well. This is a standard density argument: the solutions over `F`
of a linear system are Zariski dense in its solutions over `K`, and the determinant does not vanish
identically on them.

## Declarations

- `exists_det_ne_zero`: for `[Infinite F]`, coefficients `c : ι → n → n → F`, right-hand sides
  `r : ι → F`, and `M : Matrix n n K` with `M.det ≠ 0` and
  `∀ i, ∑ k, ∑ l, algebraMap F K (c i k l) * M k l = algebraMap F K (r i)`, there is
  `A : Matrix n n F` with `A.det ≠ 0` and `∀ i, ∑ k, ∑ l, c i k l * A k l = r i`.

## Proof

Let `W` be the `F`-span in `K` of `1` and the entries of `M`; it is finite dimensional, with a
basis `b_1, …, b_m`. Expanding each entry `M k l = ∑ j, coord j k l * b_j` and `1 = ∑ j, e j * b_j`
in this basis gives matrices `coord j` over `F` and scalars `e j` in `F`. Taking the `b_j`-coordinate
of the `i`-th condition (which holds in `W`) gives, for every `i` and `j`,

`∑ k, ∑ l, c i k l * coord j k l = r i * e j`.

Consider the polynomial `det (∑ j, X_j • coord j) * (∑ j, e j * X_j)` in `m` variables over `F`.
Evaluating at `X_j = b_j` gives `det M * 1 ≠ 0`, so the polynomial is nonzero. Since `F` is
infinite, a nonzero polynomial has a nonvanishing value at some point `a : Fin m → F`
(`MvPolynomial.funext`). Put `t = ∑ j, e j * a j ≠ 0` and `A = t⁻¹ • ∑ j, a j • coord j`. Then
`det A ≠ 0`, and by the coordinate identities

`∑ k, ∑ l, c i k l * A k l = t⁻¹ * ∑ j, a j * (r i * e j) = r i`.
