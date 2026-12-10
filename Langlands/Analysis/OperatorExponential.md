# Exponential series of a Lie algebra acting with factorial growth

Module: `Langlands.Analysis.OperatorExponential`.

The setting is abstract. `L` is a real normed space (later a real Lie algebra `𝔤`), `V` a real
vector space, `op : L →ₗ[ℝ] End V` a linear map (later the action of `𝔤` on a `(𝔤, K)`-module)
and `ι : V →ₗ[ℝ] H` a linear map into a real normed space (later the inclusion of `V` into the
Hilbert completion of `V`). No Lie bracket and no injectivity of `ι` are assumed.

For `Z : Fin n → L`, `word op Z = op Z₀ ∘ ⋯ ∘ op Z_{n-1}`. The hypothesis of the module is the
**uniform factorial bound** `FactorialBound ι op R`: every `v ∈ V` has a constant `C` with

`‖ι (op Z₀ ⋯ op Z_{n-1} v)‖ ≤ C Rⁿ n! ∏ ‖Zᵢ‖`  for all `n` and `Z`.

This bound for arbitrary words extends the estimate of N. R. Wallach, *Real Reductive Groups I*,
Academic Press, 1988, Lemma 6.A.4.1 (printed pp. 220–221). There the Casimir operator of `𝔤`
acts by a scalar and the estimate concerns the powers `Xⁿ` of a single `X ∈ 𝔤`. Such an estimate
is the input of Harish-Chandra's construction of a unitary globalization: the exponential series
of the Lie algebra action converges on vectors of an infinitesimally unitary admissible module.
The present module is the analytic part of that construction. It does not prove the bound,
which is `Langlands.Analysis.SkewFamilyGrowth.Hyp.exists_bound` (via
`Langlands.Representation.RealReductive.InfinitesimalFactorialBound`).

## Definitions

- `opExp ι op Z v = ∑' n, (n!)⁻¹ • ι (op Z ^ n v)`.
- `wordML ι op n v`: the multilinear map `Z ↦ ι (word op Z v)`; `termCML h v n` is its
  continuous version scaled by `(n!)⁻¹`, continuous by the factorial bound, and
  `series h v` is the resulting formal power series in `Z`.
- `termDeriv h v n Z`: the derivative in `Z` of the `n`-th term `(n!)⁻¹ ι (op Z ^ n v)`, the
  continuous linear map `Δ ↦ (n!)⁻¹ ∑_{i<n} ι (op Z^{n-1-i} op Δ op Z^i v)` (from
  `word_update_const`).
- `psi θ Δ = ∑' m, ((m+1)!)⁻¹ • θ^m Δ` for a continuous linear `θ : L → L`: the power series
  of `(eˣ - 1)/x` (with value `1` at `x = 0`) evaluated at the operator `θ`. In the
  application `θ = -ad Z`, and `psi θ = (1 - e^{-ad Z})/ad Z`.

## Main results

- `summable_norm_term`, `hasSum_opExp`, `norm_opExp_le`: for `0 ≤ R` and `R ‖Z‖ < 1` the series
  converges absolutely (to `opExp ι op Z v` when `H` is complete), and its sum is bounded by the
  sum of the norms of its terms.
- `hasFPowerSeriesOnBall_opExp`, `analyticAt_opExp` (`0 < R`): on the ball `‖Z‖ < 1/R` the map
  `Z ↦ opExp ι op Z v` is the sum of `series h v`; it is real analytic there.
- `factorialBound_of_basis` (`L` finite-dimensional) — **from a basis to all words**: if
  `Y` is a basis of `L` indexed by `Fin N` and for every `v` there is `C` with
  `‖ι (op (Y a₁) ⋯ op (Y aₙ) v)‖ ≤ C cⁿ n!` for all basis words, then
  `FactorialBound ι op R` holds for some `R > 0` (namely `R = |c| κ + 1` with
  `κ = ∑_b ‖Y.coord b‖`).
- `hasFDerivAt_opExp` (`H` complete): the derivative at `Z` with `R ‖Z‖ < 1` is the sum
  `∑' n, termDeriv h v n Z` of the termwise derivatives.
- `opExpDeriv_apply` (`L`, `H` complete) — the **`dexp` formula**: if `θ : L →L[ℝ] L` satisfies
  `op (θ X) = op X ∘ op Z - op Z ∘ op X` for all `X`, then
  `(∑' n, termDeriv h v n Z) Δ = opExp ι op Z (op (psi θ Δ) v)`.
  `hasDerivAt_opExp_comp` is the resulting chain rule along a curve `μ : ℝ → L`.
- `eq_zero_of_hasDerivAt_op` — **vanishing from a derivative recursion**: let `D s : V → H`
  satisfy, for `s ∈ [0, t]`, `d/ds D s u = D s (op Y u)` and `‖D s u‖ ≤ M ‖ι u‖`, and let
  `D 0 = 0`. Then `D t w = 0` if `0 ≤ t` and `R ‖Y‖ t < 1`.
  `eq_zero_of_hasDerivAt_op_global` removes the smallness condition: under the same hypotheses
  on `[0, t]` (for `0 ≤ R`), `D s w = 0` for every `s ∈ [0, t]`.
- `inner_opExp_opExp` — **isometry** (`H` a complete real inner product space `E`): if every
  `op X` is skew for the pulled-back inner product,
  `⟪ι (op X u), ι u'⟫ = -⟪ι u, ι (op X u')⟫`, then
  `⟪opExp ι op X u, opExp ι op X u'⟫ = ⟪ι u, ι u'⟫` for `R ‖X‖ < 1`.

## Proofs

- Convergence and analyticity. `FactorialBound.norm_pow_le` specialises the bound to constant
  words (`word_const`), and `norm_termCML_le` bounds the norm of the `n`-th multilinear term by
  `C Rⁿ`; the series `series h v` then has radius at least `1/R`, and its sum at `Z` is
  `opExp ι op Z v` because the diagonal value of `termCML h v n` is `(n!)⁻¹ ι (op Z ^ n v)`
  (`termCML_apply_const`).
- Basis words. Each letter is expanded as `Zᵢ = ∑_b (Y.repr Zᵢ b) Y_b`; multilinearity of
  `wordML` (`MultilinearMap.map_sum`, `map_smul_univ`) writes `ι (word op Z v)` as a sum over
  `r : Fin n → Fin N` of `(∏ᵢ Y.repr Zᵢ (rᵢ)) ι (word op (Y ∘ r) v)`. The triangle inequality,
  the hypothesis, and `Fintype.prod_sum` bound its norm by
  `(∏ᵢ ∑_b |Y.repr Zᵢ b|) |C| |c|ⁿ n!`, and `|Y.repr Z b| ≤ ‖Y.coord b‖ ‖Z‖` (continuity of
  linear maps on a finite-dimensional space) gives `≤ |C| (|c| κ + 1)ⁿ n! ∏ᵢ ‖Zᵢ‖`.
- Derivative. Each term is a polynomial map of `Z`; its derivative `termDeriv h v n Z` is
  computed from the multilinear map `wordML` along the diagonal (`hasFDerivAt_term`). The norm
  bound `norm_termDeriv_le`, `‖termDeriv h v n Z‖ ≤ n C Rⁿ ‖Z‖^{n-1}`, is summable on `‖Z‖ < r`
  for `R r < 1` (`summable_norm_termDeriv_bound`, with a radius `r` from `exists_radius`), so
  Mathlib's theorem on termwise differentiation of series (`hasFDerivAt_tsum_of_isPreconnected`)
  gives `hasFDerivAt_opExp`.
- `dexp`. In an associative `ℝ`-algebra, with `ad_R a x = x a - a x` (`adR`), the ring
  identity `mul_pow_eq_sum`, `d aⁿ = ∑_{m≤n} C(n, m) a^{n-m} (ad_R a)^m d`, gives
  `sum_pow_mul_mul_pow`:
  `∑_{i<n} a^i d a^{n-1-i} = ∑_{m<n} C(n, m+1) a^{n-1-m} (ad_R a)^m d`,
  with the power of `a` to the left. Applied in `End V` with `a = op Z`, `d = op Δ` and
  `op (θ^m Δ) = (ad_R (op Z))^m (op Δ)` (`adR_pow_op`), the `n`-th derivative term becomes
  `(n!)⁻¹ ∑_{m<n} C(n, m+1) ι (op Z^{n-1-m} op (θ^m Δ) v)`, and
  `(n!)⁻¹ C(n, m+1) = ((n-1-m)!)⁻¹ ((m+1)!)⁻¹`. Thus, with
  `G(k, m) = (k!)⁻¹ ((m+1)!)⁻¹ ι ((op Z)^k (op (θ^m Δ) v))`, the derivative term of index
  `n + 1` is the antidiagonal sum `∑_{k+m=n} G(k, m)`, and the term of index `0` vanishes.
  The family `G` is absolutely summable (from the factorial bound and `summable_psi_bound`), so
  `tsum_prod_eq_tsum_sum_antidiagonal` and `Summable.tsum_prod'` rewrite the sum of the
  derivative terms as `∑' k, ∑' m, G(k, m)`. This is the right-hand side: for the `k`-th term
  of `opExp ι op Z (op (psi θ Δ) v)` the proof uses the continuous linear map
  `powOpCLM h v Z k : X ↦ (k!)⁻¹ • ι ((op Z)^k (op X v))` (`powOpCLM_apply`), continuous by the
  factorial bound. By continuity it passes through the inner series
  `psi θ Δ = ∑' m, ((m+1)!)⁻¹ • θ^m Δ` (`ContinuousLinearMap.map_tsum`), giving
  `∑' m, (k!)⁻¹ ((m+1)!)⁻¹ ι ((op Z)^k (op (θ^m Δ) v))`.
- Vanishing. Write `w_k = op Y ^ k w` and let `C` be the constant of `w`. By induction on `N`,
  `‖D s w_k‖ ≤ M C (R‖Y‖)^{k+N} (k+N)! s^N / N!` for `s ∈ [0, t]`: the case `N = 0` is the
  hypothesis `‖D s u‖ ≤ M ‖ι u‖` with the factorial bound, and the step integrates the
  derivative `D s w_{k+1}` of `s ↦ D s w_k` from `D 0 = 0` using the one-sided mean-value
  inequality `image_norm_le_of_norm_deriv_right_le_deriv_boundary`. With `k = 0` this is
  `‖D t w‖ ≤ M C (R‖Y‖t)^N`, which tends to `0`. For the global version choose
  `τ = (R ‖Y‖ + 1)⁻¹`, so that `R ‖Y‖ τ < 1`. Induction on `n` shows `D s = 0` for
  `s ∈ [0, t]` with `s ≤ n τ`: the step applies the local statement to the shifted family
  `r ↦ D (n τ + r)`, which vanishes at `r = 0` by the induction hypothesis.
- Isometry. By skewness `⟪ι (op X^a u), ι (op X^b u')⟫ = (-1)^b ⟪ι (op X^{a+b} u), ι u'⟫`
  (`inner_pow_pow`). The product of the two absolutely convergent series is summed by
  antidiagonals (`tsum_prod_eq_tsum_sum_antidiagonal`); the coefficient of
  `⟪ι (op X^n u), ι u'⟫` is `∑_{a+b=n} (-1)^b/(a! b!) = (1-1)^n/n!`, which is `1` for `n = 0` and
  `0` otherwise (`sum_antidiagonal_inv_factorial`, from `Int.alternating_sum_range_choose`).
