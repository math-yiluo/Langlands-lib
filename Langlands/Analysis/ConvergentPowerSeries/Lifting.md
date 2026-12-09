# Lifting points of a branched covering

Variables `Fin (d + 1) ⊕ Fin n` as in `PrimeCore`. `liftPoint δ q z` is the point over
`z = (u, w)` whose `x`-coordinates are `x_j = q_j(w, u) / δ(w)`.

## Main results

- `exists_norm_lt_of_norm_lt`: a properness estimate. Let `Y` be closed, `π` and `Φ`
  continuous, with `‖y‖ ≤ Φ (π y)` on `Y`, and suppose `0` is the only point of `Y` over
  `π = 0`. Then points of `Y` over small base points are small. The proof is a compactness
  argument.
- `eval_liftPoint_eq_zero`: suppose the relations `δ(w) x_j − q_j(w, u)` lie in `P`
  (`relIdeal δ q ≤ P`), and every polynomial `g(u, w)` lying in `P` vanishes on `m = 0`. Then
  `liftPoint` lies in the zero locus of `P` over points of `m = 0` with `δ ≠ 0`. The relations
  and `exists_pow_mul_eq_rename` reduce each element of `P`, after multiplication by a power of
  `δ`, to a polynomial in `(u, w)` lying in `P`. The relation hypothesis is needed: for
  `P = (u, x − w)` in `ℂ[u, w, x]`, `m = u`, `δ = 1` and `q = 0`, the polynomials in `(u, w)` lying
  in `P` form the ideal `(u)`, yet the point with `x = 0` over `(u, w) = (0, w₀)` with `w₀ ≠ 0`
  is not in the zero locus of `P`.
- `norm_le_of_monic`: monic equations `μ_j(w, x_j)` bound the `x`-coordinates of points of the
  zero locus in terms of `w`.
- `mem_map_of_graph`: the conclusion of `mem_map_of_core`, with the lifting hypothesis replaced by
  algebraic conditions. These are: `m` and the `μ_j` monic, with `m(w, u)` and `μ_j(w, x_j)` in
  `P`; the relations `δ(w) x_j − q_j(w, u)` in `P` and `δ(w)` not in `P`; `m` has only simple
  roots over points with `δ ≠ 0`; every polynomial `g(u, w)` in `P` vanishes on `m = 0`; and the
  origin is the only point of the zero locus of `P` over `(u, w) = 0`. The lifted points are small by the properness estimate.
