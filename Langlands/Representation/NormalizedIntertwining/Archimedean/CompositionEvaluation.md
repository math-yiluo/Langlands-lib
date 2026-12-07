# Evaluation coordinates on finite-dimensional spaces of functions

This module proves three elementary facts about finite-dimensional spaces of
complex-valued functions. They are used to bound and to differentiate the
functions of a fixed finite-dimensional space through finitely many point
values. It imports only Mathlib.

## Results

- `exists_evaluationCoordinates`: a finite-dimensional subspace
  `U ⊆ (X → ℂ)` has points `p_1, …, p_n ∈ X` and functions
  `e_1, …, e_n ∈ U` with `e_i(p_j) = δ_ij` and `u = ∑_i u(p_i) e_i` for every
  `u ∈ U`.
- `exists_weighted_bound`: let `X` be nonempty and `h ≥ 0` a weight such that
  every `u ∈ U` satisfies `|u| ≤ C_u h` for some constant `C_u`. Then one
  constant `C ≥ 0` and points `p_0, …, p_n` give
  `|u(x)| ≤ C h(x) ∑_i |u(p_i)|` for all `u ∈ U` and `x ∈ X`.
- `exists_product_bound`: let `S` be a set of functions on a finite product
  `∏_i X_i`. Suppose that for each coordinate `i`, each `φ ∈ S` and each
  `m`, the partial function `x ↦ φ(m[i ↦ x])` satisfies
  `|φ(m[i ↦ x])| ≤ C_i h_i(x) ∑_a |φ(m[i ↦ p_i(a)])|`. Then one constant `K`
  gives `|φ(m)| ≤ K ∏_i h_i(m_i) ∑_b |φ((p_i(b_i))_i)|` for all `φ ∈ S`.

## Proofs

`exists_evaluationCoordinates` is proved by strong induction on the dimension.
If `U ≠ 0`, choose `u_0 ∈ U` and a point `x_0` with `u_0(x_0) ≠ 0`. Apply the
induction hypothesis to the proper subspace `U' = {u ∈ U | u(x_0) = 0}` to get
`(p_i, e_i)` for `U'`. Then add the point `x_0` and the function
`e_0 = u_0(x_0)⁻¹ (u_0 − ∑_i u_0(p_i) e_i)`. The relations `e_i(p_j) = δ_ij`
hold by construction. For `u ∈ U`, the function
`u − u(x_0) u_0(x_0)⁻¹ u_0` lies in `U'`, which gives the expansion of `u`.

`exists_weighted_bound` expands `u = ∑_i u(p_i) e_i` and bounds each `|e_i|`
by its constant times `h`. An arbitrary extra point `p_0` makes the index type
`Fin (n + 1)`, which is nonempty even when `U = 0`.

`exists_product_bound` proves, by induction on a finite set `T` of
coordinates, that
`|φ(m)| ≤ K_T ∏_{i ∈ T} h_i(m_i) ∑_b |φ(R_T(m, b))|`, where `R_T(m, b)` replaces
the coordinates in `T` by the points `p_i(b_i)`. Adding a coordinate `i ∉ T`
applies the hypothesis to the partial evaluation in the `i`-th variable at
each point `R_T(m, b)`. The resulting double sum over the new index `a` and
over `b` is bounded by a multiple of the single sum over `b`. The case
`T = univ` is the claim.
