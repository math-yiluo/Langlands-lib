# Uniform exponential decay of polynomial exponentials on cones

Module `Langlands.Analysis.PolynomialExponentialConeDecay`, namespace `Langlands.Analysis`. It
imports `Langlands.Analysis.ShiftRecurrenceBound` (shift of sequences and bounds for linear
recurrences), `Langlands.Analysis.PolynomialExponentialLimitStatement` (for `IsPolyExpWithin`) and
`Langlands.Global.AdelicLeadingCuspidalComponents` (for `Langlands.Global.polynomialFunctions`).

Throughout, `V` is a real vector space (no topology and no finiteness of dimension is used) and
exponents are real-linear maps `V →ₗ[ℝ] ℂ`, that is, elements of `V^*_ℂ`.

## Contents

- `IsPolyExpWithin A l f`, defined in `Langlands.Analysis.PolynomialExponentialLimitStatement`:
  Lapid's class `PE^V_{≤ l}(A)` (Lapid 2011, §4, p.316). It holds when
  `f(v) = ∑_{k < m} P_k(v) e^{λ_k(v)}` for all `v`, with every `λ_k ∈ A`, every `P_k` in
  `polynomialFunctions V (d_k)` (complex polynomial functions of degree at most `d_k`) and
  `∑_k (d_k + 1) ≤ l`. Lapid counts each exponent `λ` with multiplicity `deg P_λ + 1`; the
  presentation used here may repeat exponents, which does not change the class.
- `exists_polynomial_line_eval`: a polynomial function of degree at most `n` restricted to an
  affine line `t ↦ v + t • w` is a complex polynomial of degree at most `n` in `t`.
- `aeval_seqShift_sub_C_pow_mul`, `aeval_seqShift_sub_C_pow_eq_zero`: `(S - c)^n` applied to
  `q ↦ g(q) c^q` equals `q ↦ c^{q+n} (Δ^n g)(q)` (`S` the shift of sequences, `Δ` the forward
  difference); hence a polynomial of degree at most `d` times `c^q` is annihilated by
  `(S - c)^{d+1}`.
- `polyExp_ray_annihilated`: along the progression `q ↦ v + q • w`, the function
  `∑_k P_k e^{λ_k}` is annihilated by `∏_k (S - e^{λ_k(w)})^{d_k + 1}`.
- `IsPolyExpWithin.exists_seqShift_annihilator`: the same for `f ∈ PE_{≤ l}(A)`, as a product of
  at most `l` factors `S - e^{λ(w)}` with `λ ∈ A`.
- `IsPolyExpWithin.continuous_line`: `f ∈ PE_{≤ l}(A)` is continuous on every affine line.
- `one_add_div_pow_le`: `(1 + t/h)^l ≤ (max 1 (2l/(γh)))^l e^{γt/2}` for `t ≥ 0`, `γ, h > 0`.
- `exists_polyExp_ray_bound` (Lemma 3 along one ray): if `Re λ(w) ≤ -γ < 0` for every `λ ∈ A`
  and `h > 0`, there is `K ≥ 0` such that every `f ∈ PE_{≤ l}(A)` with `‖f(v + s • w)‖ ≤ M` for
  `0 ≤ s ≤ l h` satisfies `‖f(v + t • w)‖ ≤ K M e^{-γt/2}` for all `t ≥ 0`.
- `sum_update_smul`: changing one coefficient of `∑_k τ_k • w_k`.
- `exists_polyExp_cone_bound` (**Lapid 2011, Lemma 3**): for `w : Fin r → V` with
  `Re λ(w_j) ≤ -γ < 0` for all `λ ∈ A` and all `j`, and `h > 0`, there is `K ≥ 0` such that every
  `f ∈ PE_{≤ l}(A)` with `‖f‖ ≤ M` on the box `u + {∑_j s_j w_j : 0 ≤ s_j ≤ l h}` satisfies
  `‖f(u + ∑_j τ_j w_j)‖ ≤ K M e^{-(γ/2) ∑_j τ_j}` for all `τ ≥ 0`. The constant depends only on
  `r`, `l`, `γ` and `h`.
- `norm_le_of_aeval_seqShift_eq_zero_of_norm_le`: a sequence annihilated by `∏_i (S - c_i)` with
  `‖c_i‖ ≤ κ`, `κ > 0`, and `‖u_j‖ ≤ κ^j M` for `j < N`, satisfies
  `‖u_q‖ ≤ 3^N (q + 1)^N κ^q M`.
- `norm_aeval_seqShift_prod_le`: applying `∏_{c ∈ w} (S - c)` with all `‖c‖ ≤ 1` to a sequence
  bounded by `M` on `[0, n + |w|)` gives a sequence bounded by `2^{|w|} M` on `[0, n)`.
- `tendsto_aeval_seqShift`: a polynomial in the shift maps sequences tending to `0` to sequences
  tending to `0`.
- `norm_le_of_sub_mul_eq`: if `z_{p+1} - c z_p = y_p` with `‖c‖ = 1`, `z_p → 0` and
  `‖y_p‖ ≤ K ρ^p`, `0 ≤ ρ < 1`, then `‖z_p‖ ≤ K ρ^p / (1 - ρ)`.
- `norm_le_of_aeval_seqShift_prod_eq`: the iterated form for `∏_{c ∈ w} (S - c)` with all
  `‖c‖ = 1`, with the bound `K ρ^p / (1 - ρ)^{|w|}`.
- `exists_polyExp_split_ray_bound` and `exists_polyExp_split_cone_bound`: split forms of
  Lemma 3, derived here and not stated by Lapid, for a sum
  `g + R` with `g ∈ PE_{≤ l₀}(A₀)`, `R ∈ PE_{≤ l₁}(A₁)`, where every exponent in `A₀` has real
  part `0` on the ray direction `w` (for the cone: on one generator `w_{j₀}`) and every exponent
  in `A₁` real part at most `-γ < 0` on `w` (for the cone: on every generator). If `‖g + R‖ ≤ M`
  on the segment `v + [0, (l₀ + l₁) h] w` (for the cone: on the box
  `u + {∑_j s_j w_j : 0 ≤ s_j ≤ (l₀ + l₁) h}`), then
  `‖R(v + t • w)‖ ≤ K M e^{-γt/2}` (for the cone: `‖R(u + ∑_j τ_j w_j)‖ ≤ K M e^{-(γ/2) ∑_j τ_j}`)
  for all `t ≥ 0` (all `τ ≥ 0`), with `K` depending only on `l₀`, `l₁`, `γ`, `h` (and `r`). No
  bound on `g` or on `R` alone is assumed.

## Proofs

**Along one ray.** Write `t = q h + s` with `q = ⌊t/h⌋` and `0 ≤ s < h`, and consider the
sequence `u_p = f(v + s • w + p • (h • w))`. By `polyExp_ray_annihilated` it is annihilated by a
product of at most `l` factors `S - c` with `c = e^{λ(h • w)}`, so `‖c‖ ≤ κ := e^{-γh}`. The
first `l` terms are values of `f` on the segment `v + [0, l h] w`, hence bounded by `M`.
Rescaling by `κ^{-p}` (`aeval_seqShift_scaled`) moves the roots into the closed unit disc, and
`norm_le_of_aeval_seqShift_eq_zero` from `ShiftRecurrenceBound` gives
`‖u_q‖ ≤ 3^l (q + 1)^l κ^q κ^{-l} M`. The polynomial factor is absorbed into `e^{γt/2}` by
`one_add_div_pow_le`. No bound on the imaginary parts of the exponents is needed.

**On the cone.** `exists_polyExp_cone_bound` frees the coordinates one at a time: by induction on
a finite set `S` of coordinates, `‖f(u + ∑_j τ_j w_j)‖ ≤ (∏_{j ∈ S} K_j) M e^{-(γ/2) ∑_{j ∈ S} τ_j}`
whenever `τ_j ≤ l h` for `j ∉ S`. The inductive step applies the ray bound in the direction
`w_j` to the bound already obtained on the segment.

**Separating the unitary part.** For `exists_polyExp_split_ray_bound`, let `a_p` and `b_p` be
the values of `g` and `R` on the progression of step `h` through `v + s • w`, and let `P₀`
(roots of modulus `1`) and `P₁` (roots of modulus at most `κ`) be their annihilators from
`IsPolyExpWithin.exists_seqShift_annihilator`. The sequence `y = P₀(S)(a + b) = P₀(S) b` is
annihilated by `P₁(S)`; its first terms are bounded by `2^{l₀} M` by
`norm_aeval_seqShift_prod_le`, so `‖y_p‖ ≤ K₁ M ρ^p` with `ρ = e^{-γh/2}` by
`norm_le_of_aeval_seqShift_eq_zero_of_norm_le` and `one_add_div_pow_le`. The ray bound for `R`
alone (with a bound on a compact segment from `IsPolyExpWithin.continuous_line`) shows `b_p → 0`.
Inverting the factors `S - c` with `‖c‖ = 1` on sequences tending to `0`
(`norm_le_of_aeval_seqShift_prod_eq`, by summing the geometric tail) gives
`‖b_p‖ ≤ K₁ M ρ^p / (1 - ρ)^{l₀}`, hence the bound for `R` along the ray.
`exists_polyExp_split_cone_bound` applies this on the box in the direction `w_{j₀}` to bound
`R` alone on the box `u + {0 ≤ s_j ≤ l₁ h}`, and then `exists_polyExp_cone_bound` for `R`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), pp. 309–331 (registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`): §4, p.315 (polynomial exponential
functions and the multiset `E(f)` of exponents with multiplicities `deg P + 1`), p.316 (the
class `PE^V_{≤ l}(A)`), and Lemma 3, p.317. Lapid assumes `A` compact and proves Lemma 3 with
the contour-integral extrapolation formula (7), p.315, following Mœglin–Waldspurger, Lemma I.4.2.
The proofs here replace (7) by the difference equations of `ShiftRecurrenceBound`, so they need
only a bound on the real parts of the exponents along the generators, and give an explicit
exponent `γ/2`. The split forms `exists_polyExp_split_ray_bound` and
`exists_polyExp_split_cone_bound` are not stated by Lapid. At the end of §7, p.325, Lapid applies
Lemma 3 to the difference between a truncated inner product and its main term, whose boundedness
on a box comes from properties of the main term. The split forms need instead only a bound for
the sum `g + R` on the box, with `g` the main term: its exponents are purely imaginary.
