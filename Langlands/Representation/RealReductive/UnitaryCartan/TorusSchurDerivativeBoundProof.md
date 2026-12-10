# Polynomial growth of the torus Schur functions and their derivatives: proof

Module `Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurDerivativeBoundProof`.

The theorem `Langlands.RealReductive.torusSchurDerivativeBound` proves
`Langlands.RealReductive.TorusSchurDerivativeBoundStatement ι n` for every finite index type `ι`
and every `n : ℕ`. Its binders are `(ι : Type u_1) [Fintype ι] (n : ℕ)`. The section of the
statement declares `[DecidableEq ι]`, but the proposition does not use it, so it is not a parameter.
The statement is in the module
`Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurAnalysis`. It says that for every
order `k` there are `C : ℝ` and `d : ℕ` such that for every family `λ : ι → Fin n → ℤ` of
non-increasing weights and every `θ : TorusAngles ι n`,

`‖iteratedFDeriv ℝ k (torusSchurValue ι n λ) θ‖ ≤ C (1 + ∑_{i, a} |λ_{i a}|)^d`.

The proof takes

`C = (n!)^{|ι|} · ((n + 3)^{n·n})^{|ι|} · (|ι| · 2n(n + 3))^k`, `d = n·n·|ι| + k`.

It never uses the hypothesis that the weights are non-increasing. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

The auxiliary declarations are in the namespace
`Langlands.RealReductive.TorusSchurDerivativeBound`. Write `z_{i,a} = e^{i θ_{i,a}}`
(`circlePoint (θ (i, a))`) and `S = ∑_{i, a} |λ_{i a}|`.

## Step 1: finite exponential sums

For a real normed space `E`, `ExpSumBound F A R` says that `F : E → ℂ` equals
`x ↦ ∑_j c_j e^{i ℓ_j(x)}`, a sum over a finite type of coefficients `c_j ∈ ℂ` times
exponentials of continuous real linear forms `ℓ_j : E →L[ℝ] ℝ`, with `∑_j ‖c_j‖ ≤ A` and
`‖ℓ_j‖ ≤ R` for every `j`.

- `norm_iteratedFDeriv_circlePoint_comp_le`: `‖D^k (x ↦ e^{i ℓ(x)})(x)‖ ≤ ‖ℓ‖^k`. The function
  is `circlePoint ∘ ℓ`. By `ContinuousLinearMap.iteratedFDeriv_comp_right` its `k`-th derivative
  is that of `circlePoint` at `ℓ(x)` composed with `ℓ` in each argument, so
  `ContinuousMultilinearMap.norm_compContinuousLinearMap_le` bounds its norm by
  `‖D^k circlePoint(ℓ x)‖ · ‖ℓ‖^k`. Here `‖D^k circlePoint(t)‖ = ‖i^k e^{it}‖ = 1`
  (`iteratedDeriv_circlePoint`, by induction from `hasDerivAt_circlePoint`, and
  `norm_iteratedFDeriv_eq_norm_iteratedDeriv`).
- `ExpSumBound.norm_iteratedFDeriv_le`: if `ExpSumBound F A R` and `0 ≤ R`, then
  `‖D^k F(x)‖ ≤ A R^k`. The derivative of the finite sum is the sum of the derivatives
  (`iteratedFDeriv_fun_sum_apply`), constants come out (`iteratedFDeriv_const_smul_apply'`), and the
  previous bound applies to each term.
- Closure properties: `ExpSumBound.mul` (bounds `A B` and `R + S`; the index type is the product
  and `e^{iℓ} e^{iℓ'} = e^{i(ℓ + ℓ')}`), `ExpSumBound.add` (bounds `A + B` and a common `R`;
  disjoint union of index types), `ExpSumBound.const_mul` (bound `‖a‖ A`), `ExpSumBound.mono`,
  `ExpSumBound.congr`. There are also the basic cases `expSumBound_circlePoint` (`1` and `‖ℓ‖`),
  `expSumBound_one` (`1` and `0`) and `expSumBound_zero` (`0` and any `R`). By induction on
  finsets, `expSumBound_prod` (bounds `∏ A_i` and `∑ R_i`) and `expSumBound_sum` (bounds `∑ A_i`
  and a common `R`) follow.
- `expSumBound_det`: if every entry `M a b` of an `m × m` matrix of functions satisfies
  `ExpSumBound (M a b) A R`, then `x ↦ det (M · · x)` satisfies it with `m! A^m` and `m R`, from
  the Leibniz expansion `Matrix.det_apply'` (each sign has norm `1`).

## Step 2: complete homogeneous polynomials at points of the circle

Fix `i : ι` and take `E = TorusAngles ι n` with its sup norm. Each coordinate projection
`θ ↦ θ (i, a)` has norm at most `1` (`norm_proj_le`).

- `expSumBound_monomial`: for a multiset `s` of elements of `Fin n`, the product
  `∏_{a ∈ s} z_{i,a}` satisfies `ExpSumBound` with `1` and `card s`. The proof is by induction on
  `s`, using `ExpSumBound.mul`.
- `expSumBound_hsymm`: Mathlib defines `MvPolynomial.hsymm (Fin n) ℂ k` as the sum over
  `s : Sym (Fin n) k` of the monomials `∏_{a ∈ s} X_a`. Evaluated at `z_i` it therefore satisfies
  `ExpSumBound` with `card (Sym (Fin n) k)` and `k`.
- `card_sym_le`: `card (Sym (Fin n) k) ≤ (k + 1)^n`. The map sending a multiset to its vector of
  multiplicities, each at most `k`, is injective into `Fin n → Fin (k + 1)`.
- `expSumBound_completeSymm`: the polynomial `completeSymm (Fin n) ℂ k` is `h_k` for `k ≥ 0`
  and `0` otherwise. If `k.toNat ≤ K`, its value at `z_i` satisfies `ExpSumBound` with
  `(K + 1)^n` and `K`.
- `expSumBound_jacobiTrudi`: if `(μ a - a + b).toNat ≤ K` for all `a, b : Fin n`, then the
  Jacobi–Trudi determinant `jacobiTrudi ℂ μ` evaluated at `z_i` satisfies `ExpSumBound` with
  `n! ((K + 1)^n)^n` and `n K`. Evaluation commutes with the determinant (`RingHom.map_det`), so
  `expSumBound_det` applies.
- `expSumBound_zpow`: `(∏_a z_{i,a})^m = e^{i m ∑_a θ_{i,a}}` (`Langlands.RealReductive.prod_circlePoint`,
  `Langlands.RealReductive.circlePoint_zpow`). It satisfies `ExpSumBound` with `1` and `|m| n`.

## Step 3: the bound

Let `T = 1 + S`, so that `|λ_{i a}| ≤ T` for all `i, a` and `T ≥ 1`.

- `abs_torusLastWeight_le`: `m_i = torusLastWeight (λ i)` satisfies `|m_i| ≤ T`.
- `expSumBound_factor`: the factor of `torusSchurValue` attached to `i` is
  `(∏_a z_{i,a})^{m_i} · s_{λ_i - m_i}(z_i)`. For `a, b : Fin n` the Jacobi–Trudi index satisfies
  `λ_{i a} - m_i - a + b ≤ 2T + n ≤ (n + 3)T - 1`. Step 2 with `K = (n + 3)T - 1`, together with
  `ExpSumBound.mul`, gives the bounds `n! ((n + 3)T)^{n·n}` and `2n(n + 3)T`.
- `expSumBound_torusSchurValue`: by `expSumBound_prod` over `i ∈ ι`, `torusSchurValue ι n λ`
  satisfies `ExpSumBound` with `A = (n! ((n + 3)T)^{n·n})^{|ι|}` and
  `R = |ι| · 2n(n + 3)T`.
- `torusSchurDerivativeBound`: since this `R` is nonnegative, `ExpSumBound.norm_iteratedFDeriv_le`
  gives `‖D^k s_λ(θ)‖ ≤ A R^k`, and `bound_rearrange` rewrites `A R^k` as `C T^d` with the constants
  above.

## Mathematical origin

The bound is elementary. `s_λ(θ)` is a Laurent polynomial in the `z_{i,a}`, the coefficients
have `ℓ¹`-norm polynomially bounded in `1 + S`, the frequencies have size linearly bounded in
`1 + S`, and each derivative in `θ` multiplies a monomial `z^ν` by `i ν_{i,a}`. The proof follows
the outline in the "Growth" paragraph of `TorusSchurAnalysis.md`: the Jacobi–Trudi determinant is
expanded by the Leibniz formula into unimodular exponentials, which are counted. Two
simplifications are made: the number of monomials of `h_k` is bounded by `(k + 1)^n` instead of
`binom(k + n - 1, n - 1)`, and the frequencies are bounded through the norms of the linear forms
`ℓ_j`. In the proof of `UnitaryStableSmoothExtensionStatement` (Shelstad, *Orbital integrals,
endoscopic groups and L-indistinguishability for real groups*, 1983, Lemma 2.9.2) this bound is
what makes the character expansion of the stable orbital integral on the compact torus converge
with all its derivatives.
