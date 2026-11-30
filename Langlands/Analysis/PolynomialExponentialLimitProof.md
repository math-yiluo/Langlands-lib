# Proof of Lapid's Lemma 1

Module `Langlands.Analysis.PolynomialExponentialLimitProof`. It imports
`Langlands.Analysis.PolynomialExponentialLimitLoose`, and through it
`Langlands.Analysis.PolynomialExponentialLimitOneDim` and
`Langlands.Analysis.PolynomialExponentialLimitStatement`, and Mathlib's pigeonhole principle,
sequential compactness and subsequence criterion for convergence. The theorem
`Langlands.Analysis.polynomialExponentialLimit` has type
`Langlands.Analysis.PolynomialExponentialLimitStatement`.

In Lapid's Lemma 1, `E` is a finite-dimensional real normed space and `A ⊆ Hom_ℝ(E, ℂ)` has
compact image in `E →L[ℝ] ℂ`. A sequence in `PE_{≤ l}(A)` (`IsPolyExpWithin A l`) that converges
pointwise on a nonempty open set `U` to `g` converges at every point of `E`. Its limit `G` lies in
`PE_{≤ l}(A)`, and `G = g` on `U`. The same theorem is also available as
`Langlands.Analysis.PolyExpLimit.polynomialExponentialLimit`, the name used inside the proof's
namespace. The supporting results below are in the namespace `Langlands.Analysis.PolyExpLimit`.

## Source and comparison

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), §4, Lemma 1 and its proof, printed p. 316 (PDF
p. 325 of the volume). The extrapolation formula (7) and the difference criterion (5) it uses
are on printed p. 315 (PDF p. 324). The volume PDF is registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
`760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.

Lapid translates the open set to contain `0` and passes to a subsequence with a fixed number of
exponents counted with multiplicity. On the real line he takes limits in the extrapolation
formula (7), whose coefficients depend continuously on the exponents. In higher dimension he
restricts to lines for pointwise convergence, then applies the difference criterion (5) to the
limiting functions. The criterion bounds the exponent multiset of the limit by the multiset of
limiting exponents.

Lean samples the solutions of a bidiagonal differential system on lines through a point of `U`.
It reconstructs a polynomial exponential expression for the limit by dimension induction and
recovers the exponent multiset bound by applying a differential operator along generic directions.
The final subsequence argument uses uniqueness on `U` to obtain convergence of the whole sequence.

## The proof

Throughout, a *fixed-shape sequence* is `f_j = ∑_{k < m} P_{j,k} e^{λ_{j,k}}` with
`P_{j,k} ∈ polynomialFunctions V (d_k)` for fixed degree bounds `d : Fin m → ℕ`, and with
exponents converging pointwise, `λ_{j,k}(v) → μ_k(v)` for every `v`. Write
`N = ∑ₖ (d_k + 1)`.

**Limits along a line (`tendsto_line`).** Fix `x, w ∈ V`. Let `L` be a left inverse of the
sampling operator, at a finite set `S` of real numbers, for the roots `shapeRoots d (μ_k(w))_k`.
Suppose `f_j(x + s w)` converges to `g(s)` for every `s ∈ S`. Then `f_j(x + t w)` converges for
every real `t`, to `sol N (shapeRoots d (μ_k(w))_k) (L (g|_S)) t`. By `exists_line_sol_shape`,
`f_j(x + t w) = sol N r_j Y_j t` with `r_j = shapeRoots d (λ_{j,k}(w))_k`. The roots converge by
`continuous_shapeRoots`. So `Y_j → L (g|_S)` by the limit lemma `tendsto_of_sample`, and the
claim follows from the joint continuity of `sol` (`continuous_sol`).

**Convergence everywhere (`exists_tendsto_everywhere`).** On a real normed space, suppose a
fixed-shape sequence converges on a nonempty open set `U`. Then it converges at every point. For
`v ∈ U` and any `x`, `exists_sample` gives a finite set `S` of parameters `s` with
`v + s(x − v) ∈ U` that determines the solutions of the limiting system. `tendsto_line` at
`t = 1` then gives convergence at `x`.

**The limit is loose (`mem_loose_of_tendsto_aux`, `mem_loose_of_tendsto`).** If a fixed-shape
sequence on a finite-dimensional real vector space converges everywhere to `G`, then
`G ∈ loose V`. The proof is by induction on `n = dim V`. For `n = 0` the function `G` is
constant. For `n + 1`, choose a linear isomorphism `e : V ≃ (Fin n → ℝ) × ℝ`
(`LinearEquiv.ofFinrankEq`). Let `ι` be the inclusion of the first factor and `b = e⁻¹(0, 1)`,
so that every `v` is `ι(x') + t b`.

- For each real `s`, the slice `x' ↦ G(ι x' + s b)` is the everywhere limit of a fixed-shape
  sequence on `Fin n → ℝ`. Its polynomials are `x' ↦ P_{j,k}(ι x' + s b) e^{λ_{j,k}(s b)}`, which
  have the same degree bounds by `pol_translate` and `polynomialFunctions_comp_linear`. Its
  exponents are `λ_{j,k} ∘ ι`. By the induction hypothesis the slice is loose.
- Take a finite sampling set `S` and a left inverse `L` for the roots `shapeRoots d (μ_k(b))_k`.
  These are chosen once, independently of `x'`. By `tendsto_line` and uniqueness of limits,
  `G(ι x' + t b) = sol N (shapeRoots d (μ_k(b))_k) (L (G(ι x' + s b))_{s ∈ S}) t`.
- Expanding with `sol_eq_sum` writes `G` as a finite sum of products `a_i(x') · σ_i(t)`. Each
  `a_i` is a coordinate of `L` applied to the samples, hence a linear combination of slices. Each
  `σ_i = sol N r eᵢ` is loose in one variable (`sol_mem_loose`). Products and linear pullbacks of
  loose functions are loose, so `G` is loose.

The induction is over vector spaces `V : Type`. This suffices, since the statement quantifies over
`E : Type`.

**Exponents and degrees of the limit (`isPolyExpWithin_of_tendsto`).** If a fixed-shape sequence
converges everywhere to a loose `G`, then `IsPolyExpWithin (Set.range μ) N G`. Write
`G = ∑_{κ ∈ K} R_κ e^{κ}` with distinct exponents and a common degree bound `M` (`exists_repr`).
Decompose `R_κ = ∑_{r ≤ M} H_{κ,r}` into homogeneous components (`exists_homogeneous`). Let
`ρ_0, …, ρ_{N−1}` be the entries of `shapeRoots d μ`, and let `s(κ)` be the number of `i < N` with
`ρ_i = κ`. Let `F = K ∪ {ρ_i}`.

- Let `w` be generic for `F`, meaning that distinct members of `F` take distinct values at `w`.
  On the ray `t ↦ t w`, `tendsto_line` (with `x = 0`) and uniqueness of limits give
  `G(t w) = sol N (shapeRoots d (μ_k(w))_k) Y t`. Homogeneity also gives
  `G(t w) = ∑_{κ ∈ K} q_κ(t) e^{κ(w) t}` with `q_κ(t) = ∑_r H_{κ,r}(w) t^r`.
- By `ev_T_eq_zero_of_eq_sol`, the sum obtained by applying `∏ᵢ (d/dt − ρ_i(w))` is zero.
  The values `κ(w)`, `κ ∈ K`, are distinct, so `ev_eq_zero_of_forall` shows that each transformed
  polynomial is `0`.
  By genericity, `ρ_i(w) = κ(w)` exactly when `ρ_i = κ`, so exactly `s(κ)` of the factors act on
  `q_κ` as differentiation, and `iterate_eq_zero_of_shiftComp` gives `q_κ^{(s(κ))} = 0`. Hence
  `H_{κ,r}(w) = 0` for `r ≥ s(κ)`.
- `eq_zero_of_generic` extends this to every `w`: `H_{κ,r} = 0` for `r ≥ s(κ)`. So `R_κ` has
  degree at most `s(κ) − 1`, and `R_κ = 0` when `s(κ) = 0`.
- Keep `K' = {κ ∈ K : s(κ) > 0}`. Every `κ ∈ K'` equals some `ρ_i`, hence some `μ_k`. The sets
  `{i < N : ρ_i = κ}` are disjoint, so `∑_{κ ∈ K'} s(κ) ≤ N`. `isPolyExpWithin_of_finset` with
  degree bounds `s(κ) − 1` concludes.

**Subsequences (`Shape`, `Realizes`, `exists_realizes`, `exists_subseq`).** `Shape l` is the
finite type of pairs `(m, d)` with `m ≤ l` and `d : Fin m → {0, …, l}`. `Realizes A l σ F` says
that `F` has a presentation of shape `σ` with exponents in `A` and `∑ₖ (d_k + 1) ≤ l`.
`exists_realizes` gives every member of `PE_{≤ l}(A)` a shape. Under the hypotheses of Lemma 1,
`exists_subseq` produces a strictly increasing `φ` and `G ∈ PE_{≤ l}(A)` with `f_{φ(n)} → G`
everywhere, as follows.

- Some shape occurs infinitely often (`Finite.exists_infinite_fiber`), which gives a first
  subsequence of fixed shape (`extraction_of_frequently_atTop`).
- The exponents, viewed in the compact set `(image of A)^m` in `(E →L[ℝ] ℂ)^m`, have a convergent
  subsequence (`IsCompact.tendsto_subseq`). Its limits are images of elements `μ_k ∈ A`, and
  evaluation is continuous, so `λ_{j,k}(v) → μ_k(v)` for every `v`.
- The three fixed-shape steps above give the everywhere limit `G` in `PE_{≤ N}` with exponents
  among the `μ_k ∈ A`. Since `N ≤ l`, `G` is in `PE_{≤ l}(A)`.

**Lemma 1 (`polynomialExponentialLimit`).** `exists_subseq` gives `φ` and `G`, and `G = g` on `U`
by uniqueness of limits. To show `f_n(x) → G(x)` for every `x`, it suffices that every
subsequence `f_{ns(n)}` has a further subsequence converging to `G(x)`
(`tendsto_of_subseq_tendsto`). Applied to the subsequence, `exists_subseq` gives a further
subsequence with an everywhere limit `G' ∈ PE_{≤ l}(A)`, and `G' = g` on `U`. The difference
`G' − G` is loose and vanishes on `U`, so it vanishes everywhere by `eq_zero_of_eqOn_open`. Hence
the further subsequence converges to `G(x)`.
