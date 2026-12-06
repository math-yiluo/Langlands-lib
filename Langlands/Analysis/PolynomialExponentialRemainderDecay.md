# Exponential decay of a polynomial exponential remainder on a cone

Module `Langlands.Analysis.PolynomialExponentialRemainderDecay`, namespace `Langlands.Analysis`.
The class `IsPolyExpWithin A l f` (Lapid's `PE^V_{≤ l}(A)`) is defined in
`Langlands.Analysis.PolynomialExponentialLimitStatement`. The module imports
`Langlands.Analysis.PolynomialExponentialConeDecay`, which proves the cone estimates: Lapid's
Lemma 3 and the split forms `exists_polyExp_split_ray_bound` and
`exists_polyExp_split_cone_bound`. The split forms are not stated by Lapid. They are derived in
the same way as Lemma 3 and bound only the decaying part `R` of a sum `g + R` whose other part `g`
has exponents with real part `0` along a generator.

Throughout, `V` is a real vector space. No topology on `V` and no finiteness of its dimension
are used. Exponents are real-linear maps `V →ₗ[ℝ] ℂ`.

## Contents

- `isPolyExpWithin_zero`: the zero function lies in `PE_{≤ 0}(A)`.
- `IsPolyExpWithin.mono`: `PE_{≤ l}(A) ⊆ PE_{≤ l'}(A)` for `l ≤ l'`.
- `IsPolyExpWithin.add` from `PolynomialExponentialArithmetic`: if `f ∈ PE_{≤ l}(A)` and `g ∈ PE_{≤ l'}(A)`, then
  `f + g ∈ PE_{≤ l + l'}(A)`.
- `IsPolyExpWithin.sum`: for a finite family `f_k ∈ PE_{≤ l_k}(A)` with `k ∈ s`, the sum
  `∑_{k ∈ s} f_k` lies in `PE_{≤ ∑_{k ∈ s} l_k}(A)`.
- `const_mem_polynomialFunctions`: constant functions are polynomial functions of degree `0`
  (elements of `Langlands.Global.polynomialFunctions V 0`).
- `isPolyExpWithin_const_mul_exp`: for `λ ∈ A`, the function `v ↦ a e^{λ(v)}` lies in
  `PE_{≤ 1}(A)`.
- `isPolyExpWithin_mul_exp_mul_div`: for `λ ∈ A`, the function `v ↦ a e^{λ(v)} b / d` lies in
  `PE_{≤ 1}(A)`.
- `exists_pos_le_of_forall_pos`: a finite family of positive reals has a positive lower bound.
- `neg_of_nonpos_combination`: let `a = ∑_{α ∈ Δ} y_α α` be a nonzero combination of linear
  forms with all `y_α ≤ 0`. Then `a(w) < 0` for every `w` at which every `α ∈ Δ` is positive.
- `exists_cone_decay_of_polyExp_remainder` (**exponential decay of the remainder**). The data
  are:
  - a finite set `Δ` of linear forms `ev α` on `V` (the walls);
  - generators `gen j` (`j < r`) of a cone, positive on every wall;
  - families `J_x`, `M_x` of functions on `V`, indexed by the `x` satisfying `good x`.

  The hypotheses are:
  1. every `M_x` lies in `PE_{≤ l₀}(A₀)`, where `A₀` is the set of exponents with real part `0`;
  2. there are a finite set `A` of nonzero combinations `∑_{α ∈ Δ} y_α α` with all `y_α ≤ 0`, an
     integer `l` and a constant `c` such that, for every `x`, `J_x - M_x` agrees on the chamber
     translate `{T : c < α(T) for all α ∈ Δ}` with some `R_x ∈ PE_{≤ l}(A₁)`, where `A₁` is the
     set of exponents whose real part lies in `A`;
  3. there is `c₀` such that the `J_x` are uniformly bounded on every compact set `U` of cone
     coordinates whose points `∑_j y_j gen_j` satisfy `c₀ < α(∑_j y_j gen_j)` for all `α ∈ Δ`.

  Then for every `c'` there are `δ > 0`, `B` and `t₀` with the following property. For all
  `τ ≥ 0` with `∑_j τ_j ≥ t₀`, the point `∑_j τ_j gen_j` satisfies
  `c' < α(∑_j τ_j gen_j)` for all `α ∈ Δ`, and
  `‖J_x(∑_j τ_j gen_j) - M_x(∑_j τ_j gen_j)‖ ≤ B e^{-δ ∑_j τ_j}` for every `x` with `good x`.

  The constants `δ`, `B` and `t₀` do not depend on `x`. No bound on `M_x` or on `R_x` alone
  is assumed: only the sum `J_x = M_x + R_x` is bounded.

## Proofs

The closure lemmas concatenate presentations `∑_k P_k e^{λ_k}` with `Fin.append`. The sum is by
induction on the finite set.

**The decay lemma.** If `r = 0`, the cone is `{0}`, and the condition `∑_j τ_j ≥ t₀` fails for
`t₀ = 1`. Otherwise:

1. *Constants.* `exists_pos_le_of_forall_pos` gives `m > 0` with `m ≤ α(gen_j)` for all walls
   `α` and all `j`. Each `a ∈ A` is negative on every generator by
   `neg_of_nonpos_combination`, and `A` is finite, so `exists_pos_le_of_forall_pos` also gives
   `γ > 0` with `a(gen_j) ≤ -γ` for all `a ∈ A` and all `j`.
2. *Regular points.* Put `K₀ = |c| + |c₀| + |c'|` and `a = (K₀ + 1)/m`. A point
   `∑_i s_i gen_i` with all `s_i ≥ 0` and some `s_j ≥ a` satisfies `α(∑_i s_i gen_i) ≥ K₀ + 1`
   for every wall `α`, so it lies beyond all three thresholds `c`, `c₀`, `c'`.
3. *A box bound.* Let `U` be the union over `j` of the boxes `a e_j + [0, L]^r` with
   `L = l₀ + l`. It is compact (`isCompact_iUnion`, `isCompact_univ_pi`) and consists of
   regular points, so hypothesis 3 bounds every `J_x` on it by one `B₀`.
4. *Splitting.* `exists_polyExp_split_cone_bound` is applied with `A₀` as above, `A₁` the
   exponents with real part in `A`, step `h = 1` and a constant `K`. Its hypotheses hold: the
   exponents in `A₀` have real part `0` on the generator `gen_{j₀}`, and those in `A₁` have real
   part at most `-γ` on every generator.
5. *Conclusion.* Let `τ ≥ 0` with `∑_j τ_j ≥ r a`. Some coordinate satisfies `τ_j ≥ a`
   (`Finset.sum_lt_sum_of_nonempty`). Put `τ' = τ - a e_j`, so that
   `∑_i τ_i gen_i = a gen_j + ∑_i τ'_i gen_i`. On the box
   `a gen_j + {∑_i s_i gen_i : 0 ≤ s_i ≤ L}`, the sum `M_x + R_x` equals `J_x` (the points are
   regular) and is bounded by `B₀`. The splitting lemma then gives
   `‖R_x(∑_i τ_i gen_i)‖ ≤ K B₀ e^{-(γ/2) ∑_i τ'_i} = K B₀ e^{γ a/2} e^{-(γ/2) ∑_i τ_i}`.
   So `δ = γ/2`, `B = K B₀ e^{γ a/2}` and `t₀ = r a`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), pp. 309–331 (registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`), end of §7, p.325. There Lapid
combines his Lemma 3 with the polynomial exponential form of the remainder (formula (14) and
Lemma 1) to obtain exponential decay of the difference between a truncated inner product and its
main term. Lapid bounds the difference on a box using properties of the main term. The proof here
uses the derived split form of Lemma 3 instead: it needs a bound only for the truncated inner product
itself, because the main term has purely imaginary exponents. The statement is an abstraction of
that step to families of functions on a real vector space. Lapid does not formulate it in this
form.
