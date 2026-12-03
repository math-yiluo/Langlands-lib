# Polynomial exponential integrals over truncated cones

Module `Langlands.Analysis.ConeIntegralPolynomialExponential`, namespace
`Langlands.Analysis.ConeIntegral`. It imports `Langlands.Analysis.PolynomialExponentialUniqueness`
(uniqueness of polynomial exponential presentations), `Langlands.Analysis.PolynomialExponentialLimitProof`
(Lapid's Lemma 1, `Langlands.Analysis.polynomialExponentialLimit`) and
`Langlands.Global.AdelicTruncatedEisensteinPairing` (the closed form
`negativeOrthantRegularizedIntegral` of integrals over the negative orthant).

## Role and origin

Arthur's `Γ'_P(H, X)` depends on the projections of `H` and `X` to the relative split space
`𝔞_P/𝔞_G` (1981, §2, p. 13). Its alternating-sum formula uses indicators of translated cones.
Its support in that space is bounded uniformly for `X` in a compact set (Lemma 2.1, p. 14).
The Fourier transform on the relative space is entire in `λ` (Lemma 2.2, pp. 15–16). Its
explicit formula uses the vertices of the individual cones in the alternating sum. Away from
the vanishing denominators it is evaluated term by term, and at degenerate `λ` the regular
transform is obtained by continuity. Arthur uses the limit at `λ = 0` on p. 16.

Applying the shifted-cutoff identity to the pairing in Lapid (2011, formula (11), p. 321)
leads to integrals with a polynomial weight `p(h)`. This module proves the polynomial
exponential conclusion in an abstract cone setting. The hypotheses are the mixed-coordinate
isomorphisms, bounded support of the combined cutoff and a real linear form `ν` strictly
negative on the inverse images of all standard basis vectors in every mixed coordinate
system. Adding a sufficiently large positive multiple of `ν` to the exponent makes the
individual cone integrals converge.

> for every polynomial `p` of degree at most `d` and every real-linear `λ : E → ℂ`, the function
> `x ↦ ∫_E e^{λ(h)} p(h) Γ(h, x) dh` is a polynomial exponential function of `x` with at most
> `2^{|ι|} (d + 1)` exponents, counted as in Lapid's `PE_{≤ l}`, all among the exponents
> `λ ∘ conePoint S` attached to the vertices of the individual cones in the signed expansion.

Lapid's Lemma 1 gives the degree-and-multiplicity bound at degenerate exponents by a pointwise
limit of polynomial exponential functions.

## Setting and definitions

`ι` is a finite index type, `E` a finite-dimensional real normed space with its Borel σ-algebra and
an additive Haar measure `μ`, and `a, w : ι → (E →ₗ[ℝ] ℝ)` two families of linear forms.

- `mixed a w S` (for `S : Finset ι`): the linear map `E → ℝ^ι` whose `i`-th coordinate is `a_i`
  for `i ∈ S` and `w_i` for `i ∉ S`. The standing hypothesis `hb` is that every `mixed a w S` is
  bijective; `mixedEquiv hb S` is the resulting linear isomorphism.
- `gammaProd a w h x = ∏_i ([a_i(h) > 0] − [w_i(h) > x_i])` for `h ∈ E`, `x ∈ ℝ^ι`. For standard
  parabolics `Q ⊆ P`, take `ι = Δ_0^P ∖ Δ_0^Q`, the difference of the Levi simple-root sets, and
  `E = 𝔞_Q^P`. The forms `a_α` and `w_α` are the restrictions of `α` and `ϖ_α^P` to `E`,
  respectively, and `x_α = ϖ_α^P(X)`. In these coordinates the product is Arthur's
  `Γ'^P_Q(H, X)` on the relative space, by `gammaPrime_eq_prod` in
  `Langlands.Global.ArthurTruncationGammaExpansion`.
- `vertexCoord S x`: the point of `ℝ^ι` with coordinates `0` on `S` and `x_i` off `S`;
  `region a w S x = {h : mixed a w S h > vertexCoord S x}` (coordinatewise), an open simplicial
  cone.
- `conePoint hb S x = (mixed a w S)⁻¹(vertexCoord S x)`: the vertex of `region a w S x`, linear in
  `x` (`mixed_conePoint`).
- `coneEquiv hb S c = (mixed a w S)⁻¹(−c)`: a parametrization of the directions of the cone, so
  that `conePoint S x + coneEquiv S c ∈ region a w S x` exactly when every `c_i < 0`.
- `bvec i`: the standard basis vector of `ℝ^ι`.
- `changeConst μ e`: for a linear isomorphism `e : ℝ^ι ≅ E`, the positive constant with
  `∫_E f dμ = changeConst μ e · ∫_{ℝ^ι} f(y + e c) dc` for every `y` (defined as a Haar scalar
  factor, `Measure.addHaarScalarFactor`).
- `coneIntegral μ a w λ p x = ∫_E e^{λ(h)} p(h) gammaProd a w h x dμ(h)`.
- `coneSum hb μ λ P x = ∑_S (−1)^{|ι ∖ S|} · changeConst μ (coneEquiv S) · e^{λ(conePoint S x)} ·
  RegInt(z_S, P_S)`, where `z_S = (λ(coneEquiv S e_i))_i` and `RegInt` is
  `negativeOrthantRegularizedIntegral`, the closed form
  `∑_k P_k ∏_i (−1)^{k_i} k_i! / z_i^{k_i + 1}` of `∫_{c ≤ 0} e^{⟨z, c⟩} P(c) dc`.
- `genPoly hb ℓ S y`: for linear forms `ℓ_0, …, ℓ_{k−1}`, the polynomial
  `∏_j (ℓ_j(y) + ∑_i ℓ_j(coneEquiv S e_i) X_i)`, whose value at `c` is `∏_j ℓ_j(y + coneEquiv S c)`
  (`eval_genPoly`).

## Results

Change of variables and orthants:

- `changeConst_pos`, `integral_eq_changeConst_mul`, `integrable_of_comp`: the linear change of
  variables `h = y + e c` for an additive Haar measure.
- `integrableOn_negativeOrthant`, `integral_Iio_orthant`: for `Re z_i > 0`, `e^{⟨z, c⟩} P(c)` is
  integrable on the negative orthant and its integral over the open orthant is `RegInt(z, P)`.
- `negativeOrthantRegularizedIntegral_add`, `_C_mul`, `_sum`, `_eq_sum_of_subset`: `RegInt(z, ·)`
  is linear in the polynomial.

Cones:

- `gammaProd_eq_sum`: `gammaProd a w h x = ∑_S (−1)^{|ι ∖ S|} 1_{region a w S x}(h)`.
- `integral_region`: if `p(conePoint S x + coneEquiv S c) = P(c)` for a polynomial `P` and
  `Re λ(coneEquiv S e_i) > 0` for all `i`, then `1_{region S x} e^{λ} p` is integrable and its
  integral is `changeConst μ (coneEquiv S) · e^{λ(conePoint S x)} · RegInt(z_S, P)`.
- `coneIntegral_eq_coneSum_of_re_pos`: hence `coneIntegral = coneSum` when these real parts are
  positive for every `S`.

Analytic continuation (assuming `hbdd`: for each `x` the support of `h ↦ gammaProd a w h x` is
bounded):

- `integrable_coneIntegrand`: the integrand of `coneIntegral` is integrable for continuous `p`.
- `hasDerivAt_coneIntegral`: `t ↦ coneIntegral (λ + t ν') p x` is complex differentiable on `ℂ`.
- `differentiableAt_negativeOrthantRegularizedIntegral`: `RegInt(z(t), P)` is differentiable where
  every `z_i(t) ≠ 0`.
- `coneIntegral_eq_coneSum` (**identity theorem**): if a real linear form `ν` satisfies
  `ν(coneEquiv S e_i) > 0` for all `S, i`, and `λ(coneEquiv S e_i) ≠ 0` for all `S, i`, then
  `coneIntegral μ a w λ p x = coneSum hb μ λ P x` for continuous `p` and polynomials `P_S` as above.

Polynomial exponential form:

- `coneIntegral_add`, `coneIntegral_smul`: linearity in `p`.
- `exists_coneForm`: under the hypotheses of the identity theorem, for `p` of degree at most `d`
  there are polynomial functions `Q_S` on `ℝ^ι` of degree at most `d` with
  `coneIntegral μ a w λ p x = ∑_S Q_S(x) e^{λ(conePoint S x)}` for all `x`.
- `coneIntegral_isPolyExpWithin_of_ne_zero`: consequently `coneIntegral μ a w λ p` lies in
  `PE_{≤ 2^{|ι|} (d+1)}` with exponents in `{λ ∘ conePoint S}`.
- `mixed_conePoint`, `mixed_coneEquiv`: `mixed S (conePoint S x) = vertexCoord S x` and
  `mixed S (coneEquiv S c) = −c`.
- `coneIntegral_isPolyExpWithin` (**main theorem**, `ι : Type`): assume `hb`, `hbdd`, and a real
  linear form `ν` with `ν(h) < 0` whenever `mixed a w S h` is a standard basis vector. Then for every
  `p ∈ polynomialFunctions E d` and every real-linear `λ : E → ℂ`,

  `IsPolyExpWithin (range fun S => λ ∘ conePoint hb S) (2^{|ι|} (d + 1)) (coneIntegral μ a w λ p)`.

  No condition on `λ` is needed.

## Proofs

**Convergent exponents.** `gammaProd_eq_sum` expands the product `∏_i (A_i − B_i)` over subsets
`S` (the factors `A_i` for `i ∈ S`, the factors `−B_i` off `S`). The product of the indicators is
the indicator of `region S x`, since the `i`-th mixed coordinate is `a_i` on `S` and `w_i` off `S`.
On `region S x` substitute `h = conePoint S x + coneEquiv S c`. The region becomes the open
negative orthant, `λ(h) = λ(conePoint S x) + ∑_i z_{S,i} c_i`, and `p(h) = P_S(c)`. The orthant
integral is `RegInt(z_S, P_S)` (`integral_Iio_orthant`, from the Library's
`negativeOrthantRegularizedIntegral_eq_integral` and the fact that the open and closed orthants
differ by a null set).

**Identity theorem.** Put `ν' = ν` viewed as a complex-valued form and consider `λ_t = λ + t ν'`
for `t ∈ ℂ`. The exponential-polynomial factor `e^{λ_t(h)} p(h)` and its `t` derivative are
jointly continuous in `(t, h)`. For fixed `x`, the cutoff `gammaProd` is measurable, has
absolute value at most one and vanishes outside a ball by `hbdd`. On the product of that
ball with a compact neighbourhood of the parameter, the derivative factor is bounded.
Thus the derivative of the full integrand is bounded by a constant times the indicator of
the ball (`exists_bound_indicator`). The full integrand is differentiable in `t` at each
fixed `h`. Measurability in `h` and this integrable bound allow differentiation under the
integral, making `coneIntegral (λ_t) p x` entire. The right side `coneSum (λ_t)` is
holomorphic off the set `Z` of `t` with `λ(coneEquiv S e_i) + t ν(coneEquiv S e_i) = 0`
for some `S, i`. Each such equation has at
most one solution because `ν(coneEquiv S e_i) ≠ 0`, so `Z` is finite. The complement of a
countable set in `ℂ` is connected (`Set.Countable.isConnected_compl_of_one_lt_rank`). For real `t`
large, every `Re λ_t(coneEquiv S e_i)` is positive, so both sides agree on a neighbourhood of such
a `t`. By the identity theorem for analytic functions
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) they agree on `ℂ ∖ Z`, in particular at
`t = 0`.

**Cone form.** By induction on the span defining `polynomialFunctions E d`. For a generator
`p = ∏_{j<k} ℓ_j` with `k ≤ d`, take `P_S = genPoly ℓ S (conePoint S x)`. Expanding the product
(`negativeOrthantRegularizedIntegral_genPoly`) gives

  `RegInt(z_S, P_S) = ∑_{J ⊆ {0,…,k−1}} ∏_{j ∈ J} ℓ_j(conePoint S x) · N_{S,J}`

with numbers `N_{S,J}` independent of `x`. So the coefficient `Q_S(x)` of `e^{λ(conePoint S x)}` in
`coneSum` is a linear combination of the products `∏_{j ∈ J} (ℓ_j ∘ conePoint S)(x)` with `|J| ≤ d`
(`prod_finset_mem_pol`). Sums and scalar multiples follow from the linearity of `coneIntegral` in
`p`; polynomial functions are continuous (`continuous_of_mem_pol`), which gives the integrability
needed there. The bound `2^{|ι|} (d+1)` then comes from `isPolyExpWithin_of_fintype_sum` with
`σ = Finset ι`.

**Degenerate exponents.** The hypothesis on `ν` gives `ν(coneEquiv S e_i) > 0`, since
`mixed S (−coneEquiv S e_i) = e_i`. For `s_n = 1/(n+1)`, the exponent `λ + s_n ν'` is nondegenerate
for all large `n`: for fixed `S, i` at most one `n` makes `λ(coneEquiv S e_i) + s_n ν(coneEquiv S e_i)`
vanish. Fix `m`. For `r = 1/(m+1)` let

  `A_m = ⋃_S {(λ + s ν') ∘ conePoint S : 0 ≤ s ≤ r}`,

a compact set of linear maps (the image of finitely many intervals under continuous maps into
`(ℝ^ι →L[ℝ] ℂ)`). For `n` large, `coneIntegral (λ + s_n ν') p` lies in `PE_{≤ l}(A_m)`
(`l = 2^{|ι|} (d+1)`), and it converges pointwise to `coneIntegral λ p` as `n → ∞`, by the
continuity of `t ↦ coneIntegral (λ + t ν') p x` at `t = 0`. Lapid's Lemma 1
(`polynomialExponentialLimit`, with `U` the whole space) puts the limit in `PE_{≤ l}(A_m)`.
`IsPolyExpWithin.iInter` gives `coneIntegral λ p ∈ PE_{≤ l}(⋂_m A_m)`. Finally
`⋂_m A_m ⊆ {λ ∘ conePoint S}`. If `κ ∈ ⋂_m A_m`, some `S` occurs at every level `m`: otherwise
each `S` fails from some level `m_S` on, and `κ ∈ A_M` for `M = max_S m_S` is a contradiction,
the sets `A_m` being decreasing. For that `S`, `κ(x) = λ(conePoint S x) + s_m ν(conePoint S x)`
with `0 ≤ s_m ≤ 1/(m+1)`, and letting `m → ∞` gives `κ = λ ∘ conePoint S`.

## Sources

- J. Arthur, *The trace formula in invariant form*, Ann. of Math. 114 (1981), §2: the function
  `Γ'_P(H, X)` (p. 13), its compact support on `𝔞_P/𝔞_G` (Lemma 2.1, p. 14) and the regular
  Fourier transform (Lemma 2.2, pp. 15–16), including the limit at zero on p. 16.
  The theorem here allows polynomial weights and abstract cone data, and bounds the
  degree-weighted exponent count using Lapid's Lemma 1.
- J. Arthur, *An introduction to the trace formula*, in *Harmonic Analysis, the Trace
  Formula, and Shimura Varieties*, Clay Math. Proc. 4 (2005), printed p. 26 for the
  relative simple-root and weight bases.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
  Certain L-Functions, Clay Math. Proc. 13 (2011): §4, printed pp. 314–316, for polynomial
  exponential functions, the class `PE_{≤ l}(A)` and Lemma 1, used here for degenerate exponents;
  formula (11), p. 321, for the application to truncated inner products.
