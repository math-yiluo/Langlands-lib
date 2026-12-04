# Polynomial exponential integrals over a translated simplicial cone

Module `Langlands.Analysis.TranslatedConeIntegral`, namespace `Langlands.Analysis.ConeIntegral`.

The module `Langlands.Analysis.ConeIntegralPolynomialExponential` treats the alternating sums of
cones of Arthur's function `Γ'` (Arthur 1981, *The trace formula in invariant form*, §2,
pp. 13–16). The
`ω`-twisted integrals of Lapid (2011, §5.2, p.320) involve a single cone: the support of
`τ_Q^P(H − T) τ̂_P(H − T)` in `𝔞_Q^G` is a translate `t(T) + R₀` of one open simplicial cone. The
integral of a polynomial times `e^{λ}` over it converges absolutely when `Re λ` is negative on each
generating ray of the cone, as in Lapid 2011, §4, Lemma 2, p.316. This module computes the
integral of a polynomial times an exponential over such a translate in closed form, keeping the
dependence on the exponent and on the vertex explicit. The result is internal: it is the
elementary computation behind the hyperplane singularities of Lapid's regularized integrals and
their polynomial exponential dependence on `T` (Lapid 2011, Lemma 5 (2), p.321).

## Setting

As in `Langlands.Analysis.ConeIntegralPolynomialExponential`: `ι` is a finite index type, `E` a
real normed space with an additive Haar measure `μ`, and `a, w : ι → (E →ₗ[ℝ] ℝ)` two families of
linear forms such that every mixed coordinate system `mixed a w S` is bijective (`hb`). For a
subset `S ⊆ ι` the cone is `R₀ = region a w S 0 = {h | a_i(h) > 0 for i ∈ S, w_i(h) > 0 for
i ∉ S}`, with parametrization `coneEquiv hb S : ℝ^ι ≃ E`, which maps the open negative orthant
onto `R₀`. Thus `u_i = coneEquiv hb S (bvec i)` is the negative of the `i`-th generating ray `−u_i`
of `R₀`, and the hypothesis `Re λ(u_i) > 0` below says that `Re λ` is negative on every generating
ray, the convergence condition of Lapid's Lemma 2. Finally `C = changeConst μ (coneEquiv hb S) > 0`.

## Results

* `integral_translatedCone_prod`: for linear forms `ℓ_0, …, ℓ_{k−1}`, a real-linear
  `λ : E → ℂ` with `Re λ(u_i) > 0` for all `i`, and `t ∈ E`, the function
  `1_{t + R₀} e^{λ} ∏_j ℓ_j` is integrable and
  `∫_{t + R₀} e^{λ(h)} ∏_j ℓ_j(h) dμ(h) = C e^{λ(t)} RegInt(λ(u_·), genPoly ℓ S t)`,
  where `RegInt` is `negativeOrthantRegularizedIntegral` and `genPoly ℓ S t` is the polynomial
  `∏_j (ℓ_j(t) + ∑_i ℓ_j(u_i) X_i)`. Proof: translate by `t` (invariance of `μ`), which replaces
  the product by `h ↦ ∏_j ℓ_j(t + h)` and produces the factor `e^{λ(t)}`, and apply
  `integral_region` at the vertex `0` with `eval_genPoly`.
* `exists_translatedCone_closedForm`: for every polynomial function `p` of degree at most `d`
  on `E` there are a finite index type `σ`, polynomial functions `Q_r` of degree at most `d` on `E`
  and polynomials `R_r` in the variables `X_i` (`r ∈ σ`) such that for every `λ` with
  `Re λ(u_i) > 0` and every `t`, `1_{t + R₀} e^{λ} p` is integrable and
  `∫_{t + R₀} e^{λ} p dμ = C e^{λ(t)} ∑_r Q_r(t) RegInt(λ(u_·), R_r)`.
  Proof: induction on the span defining the polynomial functions. For a product of `k ≤ d`
  linear forms, `negativeOrthantRegularizedIntegral_genPoly` expands the right side of the previous
  formula over the subsets `J` of the factors, with `Q_J(t) = ∏_{j ∈ J} ℓ_j(t)` and
  `R_J = ∏_{j ∉ J} ∑_i ℓ_j(u_i) X_i`. Sums and scalar multiples are handled by the linearity of
  both sides in `p`.
* `IsTranslatedConeData hb μ S d node Q R`: for a finite index type `ρ`, nodes `node_r ∈ E`,
  functions `Q_r` on `E` and polynomials `R_r` (`r ∈ ρ`), the proposition that every `Q_r` is a
  polynomial function of degree at most `d` and that for every polynomial function `p` of degree
  at most `d`, every `λ` with `Re λ(u_i) > 0` and every `t`, `1_{t + R₀} e^{λ} p` is integrable and
  `∫_{t + R₀} e^{λ} p dμ = C e^{λ(t)} ∑_r p(node_r) Q_r(t) RegInt(λ(u_·), R_r)`.
  In this form the integral depends on `p` only through finitely many values.
* `exists_isTranslatedConeData`: for finite-dimensional `E` such data exist for every `S` and
  `d`. Proof: by the Library lemma `Langlands.Archimedean.InductionStages.exists_decomposition`
  every polynomial function of degree at most `d` is `p = ∑_i (∑_l a_{i,l} p(x_{i,l})) B_i` with
  fixed polynomial functions `B_i`, points `x_{i,l}` and coefficients `a_{i,l}`; apply
  `exists_translatedCone_closedForm` to each `B_i` and collect the terms over the triples
  `(i, l, r)`.
* `isOpen_region`, `region_nonempty`: the cones `region a w S x` are open (for finite-dimensional
  `E`) and nonempty.
* `isPolyExpWithin_closedForm`: for polynomial functions `Q_r` of degree at most `d` on a real
  vector space, a real-linear `λ` and constants `c`, `N_r`, the function
  `t ↦ c e^{λ(t)} ∑_r Q_r(t) N_r` lies in Lapid's class `PE_{≤ d+1}({λ})`
  (`Langlands.Analysis.IsPolyExpWithin`).

The right side of `exists_translatedCone_closedForm` is defined for every `λ` with
`λ(u_i) ≠ 0`; when `λ` depends affinely on a complex parameter it is the meromorphic continuation
of the integral (module `Langlands.Analysis.Meromorphic.AffineDenominators`).

## A product lemma for polynomial exponential functions

* `Langlands.Analysis.IsPolyExpWithin.exp_mul_polynomial_mul`: if `g ∈ PE_{≤ l}(A)`, `μ` is a
  real-linear form and `Q` a polynomial function of degree at most `d`, then
  `v ↦ e^{μ(v)} Q(v) g(v)` lies in `PE_{≤ l (d + 1)}(μ + A)`. If `g = ∑_k P_k e^{λ_k}` with
  `deg P_k ≤ d_k` and `∑_k (d_k + 1) ≤ l`, the product is `∑_k (Q P_k) e^{μ + λ_k}` with
  `deg (Q P_k) ≤ d + d_k` and `∑_k (d + d_k + 1) ≤ ∑_k (d_k + 1)(d + 1) ≤ l (d + 1)`.
