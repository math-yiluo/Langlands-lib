# A rank-one swap intertwiner that does not vanish on the lowest `U(n)`-type

Module: `Langlands.Representation.Archimedean.LowestKTypeSwap`, namespace
`Langlands.Archimedean.LowestKType`.

Notation:
* `X(ds)` is the space of `U(n)`-finite functions of the standard module of a list `ds` of
  complex characters (`KF n ds`).
* For a character `d`, `t_d = d.exponent` and `l_d = d.weight`.
* `C(z) = ComplexSwapJacquet.chart i j hj z` is the Library's chart. It satisfies
  `C(z) s = 1 + z E_ji` for the permutation matrix `s` of the transposition `(i j)`
  (`chart_mul_swap`, from `swap_mul_transvection_mul_swap`).
* `integrand` is the integrand of the rank-one Jacquet functional, from
  `ComplexSwapJacquetChart`.

## Results

* `exists_integral_ne_zero_of_profile`: let `ds = pre ++ d :: e :: post` have length `n`, with
  `d`, `e` at the positions `i = pre.length` and `j = i + 1`, and with `0 ≤ Re(t_d - t_e)`. Let
  `F ∈ X(ds)` satisfy `F(C(z)) = exp(β · log(1 + |z|²))` for all `z`, where
  `β = -1 - (t_d - t_e) - |l_e - l_d|/2`. Then `∫_ℂ integrand ds hn i j hj c F z dz ≠ 0` for some
  `c ∈ ℂ`.
* `exists_jacquet_of_integral`: if that integral is nonzero, the functional
  `F' ↦ ∫ integrand c F'` of `ComplexSwapJacquetFunctional` is a Jacquet functional on `X(ds)`.
  It has the exponents and weights of `pre ++ e :: d :: post`, and it does not vanish at `F`.
* `exists_swap_ne_zero`: let `f ∈ X(ds)`, `k₀ ∈ U(n)` and `C ≠ 0` satisfy
  `f(C(z) k₀) = C · exp(β · log(1 + |z|²))` for all `z`. Then some intertwining map
  `S : X(pre ++ d :: e :: post) → X(pre ++ e :: d :: post)` has `S f ≠ 0`. The lists are given up
  to equality.
* `ofFn_eq_split`, `take_ofFn_comp_swap`, `drop_ofFn_comp_swap`, `ofFn_swap_eq_split`: for
  `j = i + 1`, `List.ofFn b = take i ++ b i :: b j :: drop (i + 2)` and
  `List.ofFn (b ∘ (i j)) = take i ++ b j :: b i :: drop (i + 2)`.
* `log_rho`: `log ρ = log(1 + |z|²)/2`.
* `exists_swap_lowest`: let `b : Fin n → ComplexCharacterData`, `j = i + 1` and
  `0 ≤ Re(t_{b i} - t_{b j})`. Let the weights of `b ∘ σ` be the minor weights of `(c, e)`, and
  let `f` satisfy `IsLowestVector (List.ofFn b) σ c e f`. Then some intertwining map
  `S : X(List.ofFn b) → X(List.ofFn (b ∘ (i j)))` has `S f ≠ 0`.

## Proof

* `exists_integral_ne_zero_of_profile` repeats the computation in the Library's proof of
  `ComplexSwapJacquet.exists_integral_integrand_ne_zero`, which uses the test vector only
  through the values `F(C(z)) = (1 + |z|²)^β`. The integrand is rewritten as
  `(κ_i(c) - κ_j(c)) φ(z) + (2|z|² Re c/(1 + |z|²)) β φ(z)` with `φ(z) = (1 + |z|²)^β`. This uses
  `rightDerivative_chart_diag_j` and `fderiv_exp_log_one_add_norm_sq_apply`. Then:
  * `c = 1` if `l_d = l_e`;
  * `c = i` otherwise.

  In each case the integrand is a nonzero constant times `(1 + |z|²)^{β'}` with `Re β' < -1`
  (`β' = β - 1` for `c = 1`, `β' = β` for `c = i`). The Library's
  `integral_one_add_norm_sq_cpow` computes the integral as `-π/(β' + 1) ≠ 0`.
* `exists_jacquet_of_integral`: `isComplexJacquetFunctional_functional`, with the exponents and
  weights of the swapped list read off position by position (`kappa_one`, `kappa_I`).
* `exists_swap_ne_zero`: `F = C⁻¹ · ρ(k₀) f` has the profile above. The integral lemma gives a
  Jacquet functional `ℓ` with `ℓ(F) ≠ 0`. `exists_intertwining_of_jacquet` (module
  `LowestKTypeFrobenius`) then gives `S` with `(S v)(1) = ℓ(v)`. If `S f = 0`, then
  `S F = C⁻¹ ρ(k₀)(S f) = 0`, hence `ℓ(F) = (S F)(1) = 0`, a contradiction.
* `exists_swap_lowest`: apply `exists_swap_ne_zero` with `pre = take i`, `post = drop (i + 2)`,
  `k₀ = s · P_{σ⁻¹} w₀` and `C = M(w₀) ≠ 0` (`minorMonomial_revUnitary_ne_zero`). Then
  `f(C(z) k₀) = f((1 + z E_ji) P_{σ⁻¹} w₀)`, and `lowestVector_lower_value` (module
  `LowestKTypeChart`) with `log ρ = log(1 + |z|²)/2` gives the required profile.

## Provenance

The rank-one Jacquet functional and its integral are those of the Library's
`ComplexSwapJacquetFunctional` and `ComplexSwapJacquetNonvanishing`. The intertwining map
`S` realizes, at the level of `U(n)`-finite vectors, the rank-one intertwining operator between
principal series that exchange two adjacent characters. The statement that it does not vanish
on the lowest `U(n)`-type vector is derived here; no literature statement is claimed.
