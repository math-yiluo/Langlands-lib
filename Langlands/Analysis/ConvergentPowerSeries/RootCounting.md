# Local root counting for a family of polynomials

Variables `Fin (r + 1)`: the variable `0` is the polynomial variable `u` and the variables
`Fin.succ` are the parameters `w`. `mvOfPoly m` turns a polynomial `m` in `u` with coefficients in
`ℂ[w]` into a polynomial in `Fin (r + 1)` variables (`eval_mvOfPoly`).

## Main result

`eq_zero_of_forall_root`. Suppose the following:

- `m(0, u)` has a zero of order exactly `e` at `u = 0`;
- `m(c, ·)` has only simple roots whenever `d(c) ≠ 0`, for a nonzero polynomial `d`;
- `S` is a convergent series of degree `< e` in `u`;
- near the origin, `S` vanishes at every point `(c, t)` with `m(c, t) = 0` and `d(c) ≠ 0`.

Then `S = 0`.

## Proof

1. Weierstrass division of `u^e` by `m` (`exists_preparation`) gives a Weierstrass polynomial
   `W = u^e - R = Q m`, where `Q` is a unit.
2. For small `c`, every root of `W(c, ·)` is small (`norm_lt_of_pow_eq_sum`) and is a root of
   `m(c, ·)`.
3. When `d(c) ≠ 0` these roots are simple (`derivative_eval_eq_of_eventuallyEq`), so `W(c, ·)`
   has `e` distinct roots (`card_roots_toFinset_of_simple`).
4. `S(c, ·)` has degree `< e` and vanishes at these `e` roots, so its coefficients
   (`uCoeff`, `polyOfCoeffs`) vanish at `c`.
5. The points with `d(c) ≠ 0` are dense, so the coefficients vanish by continuity.
