# One-variable polynomial exponential sums and their limits

Module `Langlands.Analysis.PolynomialExponentialLimitOneDim`, namespace
`Langlands.Analysis.PolyExpLimit`. It imports only Mathlib modules (polynomials and their
derivatives, the exponential on normed algebras, units of normed rings, the mean value theorem
and finite-dimensional linear algebra). It is the
one-variable part of the proof of Lapid's Lemma 1
(`Langlands.Analysis.PolynomialExponentialLimitStatement`), which is completed in
`Langlands.Analysis.PolynomialExponentialLimitLoose` and
`Langlands.Analysis.PolynomialExponentialLimitProof`.

## Role and origin

The functions studied here are the sums `t ↦ ∑ᵢ pᵢ(t) e^{cᵢ t}` of a real variable `t`, with
complex polynomials `pᵢ` and complex exponents `cᵢ`. Lapid (2011, §4, printed p. 315; PDF
p. 324 of the volume) treats them with an extrapolation formula (7). It writes such a function
through its values at `m` equally spaced points, with coefficients `b_i^{Γ,R}` given by contour
integrals that depend continuously on the exponents. The Lean proof obtains finite sampling and
continuous dependence by reducing the constant-coefficient linear differential equation
`∏ⱼ (d/dt − rⱼ) y = 0` to a first-order system with an upper bidiagonal matrix, solved by the
matrix exponential.

## Contents

**Polynomial operators.** `shiftDer c p = p' + c p` is the polynomial with
`d/dt (p(t) e^{ct}) = (shiftDer c p)(t) e^{ct}`. `shiftComp a j` composes
`shiftDer (a 0), …, shiftDer (a (j − 1))`, and `zeroCount a j` counts the `i < j` with `a i = 0`.

- `shiftComp_eq_zero_of_iterate` and `iterate_eq_zero_of_shiftComp`: `shiftComp a j p = 0` if and
  only if the `zeroCount a j`-th derivative of `p` is `0`. A factor with `a i ≠ 0` is injective,
  because it preserves the leading coefficient up to the factor `a i` (`shiftDer_eq_zero`). A factor
  with `a i = 0` is differentiation.

**Sums of one real variable.** `ev s c p t = ∑_{i ∈ s} pᵢ(t) e^{cᵢ t}` for real `t`, and
`evC s c p z` is the same sum at a complex `z`. `T c r j p` lists the polynomials of the function
obtained from `ev s c p` by applying `(d/dt − r_{j−1}) ⋯ (d/dt − r₀)`: its `i`-th entry is
`shiftComp (fun n => cᵢ − r n) j (pᵢ)`. The derivatives are computed in the complex variable and
restricted to the real line (`hasDerivAt_evC_T`, `hasDerivAt_ev_T`).

- `ev_eq_zero_of_forall` (**linear independence of the `tᵏ e^{ct}`**): if the exponents `cᵢ`,
  `i ∈ s`, are pairwise distinct and `ev s c p t = 0` for every real `t`, then every `pᵢ` is `0`.
  The proof is by induction on `s`. Applying `(d/dt − c_a)^{deg p_a + 1}` removes the term of the
  new index `a`. It changes every other `pᵢ` by an injective operator, since `cᵢ − c_a ≠ 0`, so
  the induction hypothesis gives `pᵢ = 0`. Then `p_a(t) e^{c_a t} = 0` for all real `t`, so `p_a`
  has infinitely many roots.

**The bidiagonal system.** `Op N` is the space of continuous linear operators on `ℂ^N`.
`bidiag N r` is the matrix `B(r)` with diagonal `r₀, …, r_{N−1}` and ones directly above the
diagonal: `(B(r) Y)ⱼ = rⱼ Yⱼ + Y_{j+1}` with `Y_N = 0`. `head N` is the first coordinate, or `0`
when `N = 0`. `sol N r Y t` is the first coordinate of `exp(t B(r)) Y`, with Mathlib's
`NormedSpace.exp` on `Op N`.

- `eq_zero_of_sol_eq_zero` (**injectivity**): if `sol N r Y` vanishes on a nonempty open set `I`
  of real numbers, then `Y = 0`. The coordinates `Fⱼ` of `F(t) = exp(t B(r)) Y` satisfy
  `Fⱼ' = rⱼ Fⱼ + F_{j+1}`. By induction on `j`, all of them vanish on `I`. So `F(t₀) = 0` for some
  `t₀`, and `Y = exp(−t₀ B(r)) F(t₀) = 0`.
- `ev_eq_sol` (**presentation**): suppose every exponent `c_k` occurs among the roots
  `r₀, …, r_{N−1}` more than `deg p_k` times, that is, `deg p_k < zeroCount (fun i => c_k − rᵢ) N`.
  Then `ev s c p = sol N r Y` on `ℝ` for some `Y`. The vector `Φ(z)` whose `j`-th coordinate is
  `evC s c (T c r j p) z` satisfies `Φ' = B(r) Φ`, because `T c r N p = 0` by the hypothesis. So
  `exp(−z B(r)) Φ(z)` has derivative `0` on `ℂ` and is constant, which gives
  `Φ(t) = exp(t B(r)) Φ(0)` and `Y = Φ(0)`.
- `ev_T_eq_zero_of_eq_sol` (**annihilation**): if `ev s c q = sol N r Y` on `ℝ`, then
  `ev s c (T c r N q) = 0`. In words, `(d/dt − r_{N−1}) ⋯ (d/dt − r₀)` kills the function, and
  the result is computed termwise on the polynomial coefficients. By induction on `j`,
  `ev s c (T c r j q)` is the `j`-th coordinate of `exp(t B(r)) Y`.

**Sampling and limits.**

- `exists_finset_separating`: in a finite-dimensional complex vector space, a family of linear
  functionals with zero common kernel has a finite subfamily with zero common kernel. The family
  spans the finite-dimensional dual space, so finitely many of its members already span it.
- `exists_sample`: for every nonempty open `I ⊆ ℝ` there is a finite set `s ⊆ I` such that
  `sol N r Y` vanishing on `s` forces `Y = 0`. This combines injectivity with the previous item.
- `sample N r s` is the operator `Y ↦ (sol N r Y t)_{t ∈ s}` from `ℂ^N` to `ℂ^s`, and
  `exists_leftInverse_sample` gives a continuous linear left inverse `L` when `s` is as above.
- `continuous_bidiag`, `continuous_sol`, `continuous_sample`: `sol N r Y t` is jointly continuous
  in the roots `r` (with the product topology on `ℕ → ℂ`), the vector `Y` and `t`. Continuity of
  the exponential on `Op N` is Mathlib's `NormedSpace.exp_analytic`.
- `tendsto_of_sample` (**limit lemma**): let `r_n → r` coordinatewise, and let `L` be a left
  inverse of `sample N r s`. If the samples `sample N r_n s (Y_n)` converge to `z`, then
  `Y_n → L z`. The operators `A_n = L ∘ sample N r_n s` converge to `L ∘ sample N r s = 1`.
  They are therefore invertible for large `n`, with `A_n⁻¹ → 1` by continuity of inversion
  (`NormedRing.inverse_continuousAt`). Then `Y_n = A_n⁻¹ (L (sample N r_n s Y_n)) → L z`.

- `sol_eq_sum`: `sol N r Y t = ∑ᵢ Yᵢ · sol N r eᵢ t`, where `eᵢ` is the `i`-th standard basis
  vector.

**The solution space.** `mono r j` is the function `t ↦ t^{q_j} e^{r_j t}`, where `q_j` is the
number of `i < j` with `rᵢ = r_j`. `solLin N r` is `Y ↦ sol N r Y` as a complex-linear map into
functions `ℝ → ℂ`.

- `mono_mem_range`: each `mono r j`, `j < N`, is in the range of `solLin N r`, by `ev_eq_sol`.
- `mono_linearIndependent`: the `mono r j`, `j < N`, are linearly independent. Within one value
  of `r` the powers `q_j` increase strictly with `j`, so this follows from `ev_eq_zero_of_forall`.
- `solLin_injective`, `range_solLin`, `sol_eq_sum_mono`: `solLin N r` is injective. Its range,
  which has dimension `N`, contains the `N`-dimensional span of the `mono r j`, so the two are
  equal. In particular every `sol N r Y` is a linear combination of the `mono r j`.

**Roots of a shape.** For degree bounds `d : Fin m → ℕ` and values `c : Fin m → α`,
`shapeRoots d c` is the sequence in which `c k` is repeated `d k + 1` times, for `k = 0, …, m − 1`
in order (indexed through Mathlib's `finSigmaFinEquiv`), followed by zeros. So the first
`∑ₖ (d k + 1)` entries are the multiset `E(f)` of Lapid for `f = ∑ₖ P_k e^{c_k}` when the `c k`
are distinct and `d k = deg P_k`.

- `shapeRoots_finSigmaFinEquiv`, `shapeRoots_mem`, `shapeRoots_comp`: the entries are the `c k`,
  every entry among the first `∑ₖ (d k + 1)` is some `c k`, and applying a map `g` with `g 0 = 0`
  to the values commutes with `shapeRoots`.
- `zeroCount_shapeRoots_ge`: `c k` occurs at least `d k + 1` times among the first
  `∑ₖ (d k + 1)` entries.
- `ev_eq_sol_shape`: if `deg p_k ≤ d k`, then `ev univ c p = sol (∑ₖ (d k + 1)) (shapeRoots d c) Y`
  for some `Y`.
- `continuous_shapeRoots`: `shapeRoots d c` depends continuously on `c`.

## Lean notes

The functions are of a real variable, but derivatives are taken in a complex variable and then
restricted to the real line with `HasDerivAt.comp_ofReal`. This uses only complex-linear
structure on `Fin N → ℂ`. The exponential lemmas are Mathlib's versions over the field `ℂ`
(`hasDerivAt_exp_smul_const`, `hasDerivAt_exp_smul_const'`,
`NormedSpace.exp_add_of_commute_of_mem_ball`).

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), §4, printed p. 315 (PDF p. 324 of the volume),
formula (7), and printed p. 316 (PDF p. 325), proof of Lemma 1, case `V = ℝ`. The volume PDF is
registered as `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
`760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
