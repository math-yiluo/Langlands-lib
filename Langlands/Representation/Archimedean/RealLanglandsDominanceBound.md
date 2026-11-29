# An upper bound for matrix coefficients along a central scaling

The module `Langlands.Representation.Archimedean.RealLanglandsDominanceBound` bounds the matrix
coefficients of a real standard module along the central scaling of a standard Levi subgroup
when the block exponents are only nonincreasing, so that the limit formula of
`RealLanglandsDominanceAsymptotics` does not apply directly. Everything is in the namespace
`Langlands.Archimedean.RealLanglandsDominance`. The results are derived: they combine the
majorization of matrix coefficients by the comparison function (`realInducedStandardBound`),
an elementary Gram determinant estimate, and the upper bound of `exists_upper` applied to an
auxiliary principal series of characters.

## Setting

Fix block sizes `sz : Fin c → ℕ` with `N = ∑ sz i`, the class `cls sz p` of a position `p`,
and the central element `d_s = scaleGL sz s = diag(s^{cls p})`. For exponents `e : ℕ → ℝ`,
`expFun N e` is the comparison function of the principal series: on `x = b κ` with `b` upper
triangular and `κ ∈ O(N)` it equals `∏_l |b_ll|^{e_l + (N−1)/2 − l}`.

## Results

- `integrable_haarK`, `integrable_torus_prod`: continuous functions on `O(N)`, and continuous
  functions of `τ_θ κ` on `O(N) ×` the torus of a list of slots, are integrable.
- `integral_torus_haarK`: `∫_{O(N)} ∫_θ F(τ_θ κ) dθ dκ = |T| ∫_{O(N)} F(κ) dκ`, where `τ_θ`
  is the torus element of the slots and `|T|` the total measure of the torus.
- `expFun_eq_ofReal`, `norm_expFun_eq`, `expFun_eq_norm`: the explicit formula above, its
  norm, and the fact that `expFun N e` takes positive real values.
- `prod_abs_pow_eq`, `one_le_prod_abs_pow`: `∏_l |b_ll|^l = ∏_{i<N} |b_{i+1,i+1} ⋯ b_{N−1,N−1}|`,
  and this product is at least `1` when all Gram determinants of `b κ` are at least `1`.
- `norm_expFun_le_add` (comparison of exponents): if all Gram determinants of `x` are at least
  `1` and `δ ≥ 0`, then `|expFun N e x| ≤ |expFun N (e + δ ·) x|`.
- `one_le_gram_mul_diagonal`, `one_le_gram_mul_scaleGL`: for `κ κᵀ = 1` and `v_r² ≥ 1`, all
  Gram determinants of `κ diag(v)` are at least `1`; in particular those of `κ d_s` for
  `κ ∈ O(N)` and `s ≥ 1`.
- `exists_norm_integral_le` (integrated comparison): for `u` an `O(N)`-finite function of the
  dual principal series of `realPositionCharacter ds` and `w` an `O(N)`-finite function of
  `realStandardModule N ds`, there is `C ≥ 0` with
  `|∫_{O(N)} u(κ g) w(κ) dκ| ≤ C ∫_{O(N)} |expFun N (−t) (κ g)| dκ` for all `g`, where
  `t = realPositionBlockExponent ds`.
- `auxList N t`: the list of the `N` characters `|·|^{t_0}, …, |·|^{t_{N−1}}`, with
  `realRank_auxList`, `isCharacterList_auxList`, `blockExponent_auxList`,
  `positionExponent_auxList`, `positionCharacter_auxList`; `expFun_neg_mem_auxList` and
  `expFun_mem_auxList` show that `expFun N (−t)` and `expFun N t` are `O(N)`-finite functions
  of the dual principal series and of the standard module of `auxList N t`.
- `exists_upper_expFun`: if `t` strictly decreases on the positions `< N`, then for some `B`,
  `∫_{O(N)} |expFun N (−t) (κ d_{n+1})| dκ ≤ B (n+1)^{scaleExponent sz t}` for all large `n`.
- `exists_upper_ds` (upper bound along the scaling): if `t = realPositionBlockExponent ds` is
  nonincreasing on the positions and `δ > 0`, then for some `B`,
  `|∫_{O(N)} u(κ d_{n+1}) w(κ) dκ| ≤ B (n+1)^{scaleExponent sz (t − δ ·)}` for all large `n`.
- `le_of_eventually_rpow`: `ε (n+1)^a ≤ B (n+1)^b` for all large `n` with `ε > 0` forces
  `a ≤ b`.
- `scaleExponent_sub`: `scaleExponent sz (t − δ ·) = scaleExponent sz t + δ ∑_p cls(p) · p`.

`exists_upper_ds` and `exists_upper_expFun` assume `RealLeviChartIntegrableStatement` and
`RealLeviParabolicIntegrationStatement`, the hypotheses of `exists_upper`.

## Proofs

`integral_torus_haarK` swaps the two integrals (`integral_integral_swap`) and uses the left
invariance of the Haar probability measure of `O(N)` (`integral_mul_left_eq_self`), since
`τ_θ ∈ O(N)` (`torusElem_mem_unitaryCompact`).

`norm_expFun_le_add` writes `x = b κ` by the Iwasawa decomposition
(`exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`). By `norm_expFun_eq` the
quotient of the two sides is `(∏_l |b_ll|^l)^δ`. The Gram determinant of the rows `i, …, N−1`
of `b κ` is the square of `b_ii ⋯ b_{N−1,N−1}` (`gram_mul`), so `one_le_prod_abs_pow` shows
`∏_l |b_ll|^l ≥ 1`, and the quotient is at least `1`.

`one_le_gram_mul_diagonal`: the padded Gram matrix of `κ diag(v)` for the rows `j, …, N−1`
equals `1 + Cᵀ C` with `C_{r,p} = [j ≤ p] √(v_r² − 1) κ_{p,r}`, because `κ κᵀ = 1`; its
determinant is at least `1` by `RealBlockLimit.one_le_det` applied to the positive
semidefinite matrix `Cᵀ C`. For `κ d_s` the entries of `v` are `s^{cls r} ≥ 1`.

`exists_norm_integral_le`: `realInducedStandardBound` with `y_1 = κ g`, `y_2 = κ` bounds the
torus coefficient `∫_θ u(τ_θ κ g) w(τ_θ κ) dθ` (`RealLeviTorus.coeffs_eq_integral`) by `C`
times the norm of `∫_θ expFun N (−t) (τ_θ κ g) expFun N t (τ_θ κ) dθ`, and
`expFun N t (τ_θ κ) = 1` because `τ_θ κ ∈ O(N)` (`expFun_mul`, `expFun_one`). Integrating
over `κ` and applying `integral_torus_haarK` on both sides gives
`|T| |∫ u(κ g) w(κ)| ≤ |T| C ∫ |expFun N (−t) (κ g)|`, and `|T| > 0`.

`exists_upper_expFun` applies `exists_upper` to `auxList N t`, whose block exponents are
`t` and hence satisfy the exponent conditions (strict decrease between classes is
`RealLeviChart.lt_of_cls_lt`), with `u = expFun N (−t)` and `h = expFun N t`. The functions
lie in the right spaces because the standard module of a list of characters is its principal
series (`realStandardModule_eq`), principal series depend only on the characters at positions
`< N` (`mem_principalSeries_of_eq`), and `expFun` is right `O(N)`-invariant. Since
`expFun N t (κ) = 1` and `expFun N (−t)` is positive, the matrix coefficient of `exists_upper`
is the integral of `|expFun N (−t) (κ d_{n+1})|`, and its bound `|c(n+1)|` is
`(n+1)^{scaleExponent sz t}` by `norm_scaleChar`, as the position exponents of `auxList N t`
are `t`.

`exists_upper_ds` combines `exists_norm_integral_le` at `g = d_{n+1}`, the pointwise
comparison `norm_expFun_le_add` with exponents `−t` and `δ`, justified on `κ d_{n+1}` by
`one_le_gram_mul_scaleGL`, and `exists_upper_expFun` for the strictly decreasing exponents
`t − δ ·`.

`le_of_eventually_rpow`: if `a > b`, then `(n+1)^{a−b} → ∞`, so eventually
`(n+1)^{a−b} ε > B`, contradicting `ε (n+1)^{a−b} (n+1)^b ≤ B (n+1)^b`.
