# A polynomial one-parameter subgroup is the exponential of its velocity

The module `Langlands.Stabilization.Elliptic.DualModel.CurveExponential` (namespace
`Langlands.Stabilization.Elliptic.DualModelConstruction.PolyCurve`) is about a polynomial
one-parameter subgroup: a map `u : ℂ → GL_ι(ℂ)` with `u (r + s) = u r · u s` whose matrix
entries are polynomials in `r` (`PolyCurve`, from
`Langlands.Stabilization.Elliptic.DualModel.Curves`). Write `M` for its matrix of polynomials
(`PolyCurve.mat`) and `V` for its velocity, the matrix of degree-one coefficients
(`PolyCurve.velocity`). The module proves the classical fact that such a subgroup is unipotent
and has the form `r ↦ exp (r V)`:

- `isNilpotent_velocity`: `V` is nilpotent. More precisely, `velocity_pow_degBound` gives
  `V ^ N = 0` where `N = degBound` is one more than the largest degree of an entry of `M`.
- `val_eq_exp`: `u r = exp (r • V)` for every complex `r`.

## Proof

1. `derivative_mat`: `M' = V M`, entry by entry. For fixed `r`, the Taylor expansion of `M` at
   `r` is `s ↦ M(r + s) = M(s) · u(r)`. Its degree-one coefficient is `M'(r)` on one side and
   `(V · u r)` on the other. So `M'` and `V M` agree at every point, hence as polynomials.
2. Let `coeffMat k` be the matrix of the degree-`k` coefficients of `M`. Then `coeffMat 0 = 1`
   (since `u 0 = 1`), and comparing degree-`k` coefficients in `M' = V M` gives
   `(k + 1) · coeffMat (k + 1) = V · coeffMat k` (`coeffMat_succ`). By induction,
   `coeffMat k = V ^ k / k!` (`coeffMat_eq`).
3. For `k = N`, all entries of `coeffMat N` vanish because their degrees are below `N`, so
   `V ^ N = 0`.
4. Since `V ^ N = 0`, `Langlands.Group.Mostow.exp_smul_eq_sum_of_pow_eq_zero` writes
   `exp (r • V)` as the finite sum `Σ_{m < N} r^m / m! · V ^ m`. Evaluating each entry of `M` at
   `r` as the sum of its coefficients times powers of `r`, and using step 2, gives the same sum.
