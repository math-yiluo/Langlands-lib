# Polynomial orbits from difference equations

`mem_polynomialFunctions_of_fwdDiff_iter_eq_zero` bounds the degree of a polynomial function on
any real vector space from its forward differences. The adelic specialization
`StandardParabolicFamily.hasPolynomialOrbit_of_exponentDifference_pow_apply_eq_zero` uses this
criterion on the orbits of the positive split component. The specialization supplies the degree
bound in the proof of the continuation step after Lapid's (13).
[Continuation proof](AdelicPolynomialOrbitRegularContinuationProof.md)

## Forward differences and degree

Let `V` be a real vector space. The submodule `polynomialFunctions V d` is the complex span of
products of at most `d` real linear forms. Lean identifies `polynomialDifference v` with the
forward difference `Δ_v p(x) = p(x + v) − p(x)`. Induction on `d` shows that `Δ_v^(d+1)` kills
this submodule, using `polynomialDifference_mem` for the degree drop and
`polynomialDifference_eq_zero_of_mem_degree_zero` for degree zero.
[Adelic exponent polynomials](AdelicExponentPolynomials.md)

Suppose `Q ∈ polynomialFunctions V N` and `Δ_v^(d+1) Q = 0` for every `v`. Induct on `N`.
When `N ≤ d`, use `polynomialFunctions_mono`. When `N = M + 1 > d`, use
`PolyExpLimit.exists_homogeneous` to write `Q` as a sum of homogeneous components. The sum
of the components of degrees at most `M` belongs to `polynomialFunctions V M` by
`PolyExpLimit.homPol_le_pol` and `polynomialFunctions_mono`.
[Homogeneous polynomial functions](../Analysis/PolynomialExponentialLimitLoose.md),
[Degree monotonicity](FiniteTranslationExponentPolynomials.md)

For the top component `H` of degree `M + 1`, `PolyExpLimit.homPol_smul` gives
`H(k v) = k^(M+1) H(v)` for natural `k`. Mathlib's `fwdDiff_iter_eq_sum_shift` and
`fwdDiff_iter_eq_factorial` then give `Δ_v^(M+1) H(0) = (M+1)! H(v)`. The same difference kills
the lower-degree sum. It also kills `Q` because it is an iterate of order at least `d + 1`.
The factorial is nonzero over `ℂ`, so `H(v) = 0` for every `v`. The induction continues with the
bound `M`.

## Orbits of the positive split component

Write `T_x` for `unnormalizedAction` by a point `x` of the positive split component `𝔄_J`, write
`H(x)` for `characterLog`, and set `D_y = T_y − y^λ`, the endomorphism
`unnormalizedExponentDifference` at the unnormalized exponent `λ`. If the orbit polynomial of
`φ` at `g` is `p`, then `T_x φ(g) = x^λ p(H(x))`. For `j : ℕ`, Lean proves

`T_x (D_y^j φ)(g) = x^λ (y^λ)^j (Δ_{H(y)}^j p)(H(x))`.

The induction on `j` uses `unnormalizedExponentDifference_apply` and `unnormalizedAction_mul`
to compare translations by `xy` and `x`. The split points commute, `H(xy) = H(x) + H(y)`, and
the character is multiplicative. Thus the next step applies one further forward difference.

Assume `HasUnnormalizedExponent` supplies orbit polynomials and that `D_y^(d+1) φ = 0` for
all `y`. By `eisensteinPositiveParameters`, `H` maps `𝔄_J` onto the real character dual. In the
identity above, varying `y` realizes every increment and varying `x` realizes every evaluation
point. Cancellation of the nonzero character factors gives `Δ_v^(d+1) p = 0` for each `v`.
The degree criterion makes the same polynomials witnesses for `HasPolynomialOrbit` at degree
bound `d`.
