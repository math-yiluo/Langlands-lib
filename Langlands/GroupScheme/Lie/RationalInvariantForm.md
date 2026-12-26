# Rational invariant forms from forms over an extension field

Let `G` be an affine group scheme locally of finite type over a field `k`, and let `L / k` be a
field extension. Vectors of the Lie algebra over `k` give vectors over `L` through the change of
coefficients `lieKernelMapLinear G (Algebra.ofId k L)`. The module shows, when `k` is infinite,
that a nondegenerate bilinear form over `L` whose values on such vectors satisfy affine linear
conditions with coefficients in `k` can be replaced by a nondegenerate form over `k` satisfying
the same conditions. Symmetry and invariance under the adjoint action of the rational points
`G(k)` are conditions of this kind, so an invariant symmetric nondegenerate form over `L` gives one
over `k`, with any prescribed rational values that the form over `L` already takes.

This is the density argument used for the Lie algebra pairings of endoscopic data: a form
constructed over an algebraic closure need not be defined over `k`, but the conditions that matter
are linear and defined over `k`, and nondegeneracy is a nonvanishing determinant.

## Declarations

- `bilinForm_apply_eq_sum`: `D x y = ∑ p, ∑ q, b.repr x p * b.repr y q * M p q`, where `M` is the
  Gram matrix `LinearMap.BilinForm.toMatrix b D` of `D` in a basis `b`.
- `toBilin_eq_add_of_sum`: for the form `Matrix.toBilin b A` of a matrix `A`, the identity
  `A(u, v) = A(u', v') + r` follows from its expression in the coordinates of `u, v, u', v'`.
- `exists_form_of_extension`: for `[Infinite k]`, a field extension `L`, a nondegenerate form `D`
  over `L` on `Additive (lieKernel G L)` and families `x y x' y'` of vectors over `k` and `r` of
  scalars with `D(x_i, y_i) = D(x'_i, y'_i) + r_i` for the images over `L`, there is a
  nondegenerate form `B` over `k` with `B(x_i, y_i) = B(x'_i, y'_i) + r_i` for all `i`.
- `exists_invariant_form_of_extension`: for `[Infinite k]`, a symmetric nondegenerate form `D`
  over `L` invariant under `adjoint G L (Lie.affineMap G (Algebra.ofId k L) g)` for every rational
  point `g`, and families `x y r` with `D(x_i, y_i) = r_i` for the images over `L`, there is a
  symmetric nondegenerate form `B` over `k`, invariant under `adjoint G k g` for all `g`, with
  `B(x_i, y_i) = r_i` for all `i`.

## Proof

For `exists_form_of_extension`, let `b` and `b_L` be the bases `lieCoordinateBasis G k` and
`lieCoordinateBasis G L`; the coordinates in `b_L` of the image of a vector over `k` are the images
of its coordinates in `b` (`lieCoordinateBasis_repr_map`). Writing each condition through the Gram
matrix `M` of `D` in `b_L` (`bilinForm_apply_eq_sum`) turns it into an affine linear condition
`∑ p, ∑ q, c_i(p, q) * M p q = r_i` on `M` with coefficients
`c_i(p, q) = x_i^p y_i^q - x'_i^p y'_i^q` in `k`. Since `D` is nondegenerate, `det M ≠ 0`. By
`Langlands.LinearAlgebra.RationalNondegenerateMatrix.exists_det_ne_zero` there is a matrix `A`
over `k` with `det A ≠ 0` satisfying the same conditions; the form `B = Matrix.toBilin b A` is then
nondegenerate, and it satisfies the conditions by `toBilin_eq_add_of_sum`.

For `exists_invariant_form_of_extension`, apply `exists_form_of_extension` to the family indexed
by the sum type of three kinds of conditions:

- `B(x_i, y_i) = B(0, 0) + r_i`, which holds over `L` by hypothesis;
- `B(u, v) = B(v, u) + 0` for all `u, v`, which holds over `L` by symmetry of `D`;
- `B(Ad(g) u, Ad(g) v) = B(u, v) + 0` for all rational points `g` and all `u, v`, which holds over
  `L` because the change of coefficients intertwines `adjoint G k g` with
  `adjoint G L (Lie.affineMap G (Algebra.ofId k L) g)` (`adjoint_naturality`) and `D` is invariant
  under the latter.

The form obtained satisfies the three kinds of conditions, which are its symmetry, its adjoint
invariance and its prescribed values.
