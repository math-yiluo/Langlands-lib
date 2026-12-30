# Degree induction for the support property at the origin

This module contains the linear algebra behind `Chart.originCore_of_iwasawa`
(module `OriginCoreAssembly`). It works with a linear form `θ` on the characters,
the filtrations `Chart.above θ j` and `Chart.deg θ j` (module `OriginCoreIwasawa`),
and root elements `e : C.RootElements` (module `OriginIwasawa`).

## Cramer's rule over the integers of `Ω`

In `integral_of_mulVec`, let `M` be a square matrix with entries of nonnegative
valuation whose determinant has valuation zero. If `M *ᵥ s` has entries of
nonnegative valuation, so does `s`. The proof views `M` over the subring
`{x | 0 ≤ ord x}`, where the adjugate stays (`RingHom.map_adjugate`). Then
`det M • s = adj M *ᵥ (M *ᵥ s)` (`Matrix.adjugate_mul`).

## Coordinates

- `Denominator.rootCoord C b` in [the denominator calculation](FacetDenominatorProof.md) is the root coordinate at `b`, as a linear form.
  `Chart.coord_root_self` and `Chart.coord_root_ne` give its values on root
  vectors, and `Chart.coord_nonneg` gives its integrality on integral vectors.
- By `Chart.eq_sum_of_mem_deg`, a vector of degree `j ≠ 0` is the sum, over the
  roots of degree `j`, of its coordinates times the root vectors.
- In `Chart.splitBound_of_deg_zero`, suppose `Y` has degree `0`, `W - Y` lies in
  `above θ 1`, and `W` is integral. Then `Y` is integral, since its nonzero
  coordinates agree with those of `W`.

## First-order terms

- In `RootElements.adjoint_sub_linear_mem_above`, if the expansion degree is at
  least `1` and `θ (root a) ≥ 0`, then
  `Ad(x_a(s)) X - X - s • ⁅C.root a, X⁆` lies deeper than `X` by
  `2 θ (root a)`. This uses the coefficients `D_{a,0} = 1` and
  `D_{a,1} = ⁅C.root a, ·⁆`. The remaining terms have `n ≥ 2`.
- In `RootElements.prod_sub_linear_mem_above`, for an ordered product along a list
  of roots of one degree `m ≥ 0`, the same holds with the sum of the first-order
  terms, up to depth `2m`. The proof is by induction on the list.
- `RootElements.prod_inv_sub_mem_above`, `RootElements.prod_inv_mem_deg` and
  `RootElements.prod_inv_sub_linear_mem_above` give the corresponding
  statements for inverses of products, through `RootElements.prod_inv`.
- `RootElements.prod_adjoint_toral` shows that a product of root elements of roots
  vanishing on `T` fixes `expand (T, 0)`.
- `RootElements.adjoint_elem_of_degree_zero` and
  `RootElements.elem_mem_of_degree_zero` show that if the expansion degree is `0`, root
  elements act trivially and so lie in the stabilizer of the bounds at the
  origin.

## The bracket matrix and its determinant

`Chart.bracketMatrix θ j Y` is the matrix of `⁅Y, ·⁆` on the root vectors of
degree `j`, in chart coordinates. `RootElements.bracketMatrix_nonneg` shows it
is integral when `Y` is, because `⁅C.root b, Y⁆ = D_{b,1} Y`.

In `Chart.det_bracketMatrix_adjoint`, let `u` preserve `deg θ j` with `j ≠ 0`.
Then the bracket matrix of `Ad(u⁻¹)(expand (T, 0))` has determinant
`∏ T (root b)` over the roots `b` of degree `j`. Let `Q` and `P'` be the
matrices of `Ad(u)` and `Ad(u⁻¹)` on these root vectors. Then `P' * Q = 1`,
and the bracket matrix equals `P' * diag(T (root b)) * Q`, by `Lie.adjoint_lie`
and `Chart.lie_expand_toral_root`.

## Degree induction

`degList R θ m` lists the roots of degree `m`. `bandList R θ k n` lists the roots
of degrees `k, …, k + n - 1`, by decreasing degree. `mem_degList`,
`mem_bandList`, `bandList_succ`, `nodup_degList` and `nodup_bandList` describe
them.

The induction in `RootElements.integral_of_band` uses four hypotheses.

- The expansion degree is at least `1`.
- `Y` is integral of degree `0`.
- Every bracket matrix of `Y` in positive degree has a determinant of
  valuation zero.
- `k ≥ 1`, and the inverse of the product `Q` of root elements along
  `bandList R θ k n` carries `Y` to an integral vector.

It concludes that every parameter of `Q` is integral. The proof is by induction
on `n`. Write `Q = Q_A · Q_k`, where `Q_k` collects the roots of degree `k`.
Then `Ad(Q_A⁻¹) Y = Y + E` with `E` in `above θ (k + 1)`. The first-order
lemmas give

`Ad(Q⁻¹) Y = Y - ∑_b s_b ⁅C.root b, Y⁆ + (terms in above θ (k + 1))`.

So the coordinates of `Ad(Q⁻¹) Y` at the roots of degree `k` are the bracket
matrix applied to the parameters `s_b`. Cramer's rule makes these parameters
integral. Then `Q_k` lies in the stabilizer (`RootElements.elem_mem`), so
`Ad(Q_A⁻¹) Y = Ad(Q_k) Ad(Q⁻¹) Y` is integral, and induction applies to `Q_A`.
