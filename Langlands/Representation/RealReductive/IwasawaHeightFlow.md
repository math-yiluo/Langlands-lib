# The `𝔞`-height along the flow `t ↦ exp(t H) g exp(-t H)`

Let `R` be a linear real reductive group in the ambient real algebra `𝔸`, with positive
involution `†`, maximal compact subgroup `K`, and trace form `B(X, Y)` (the regular trace of
`X Y` on `𝔸`). Let `P` be a parabolic pair with split part `𝔞`, nilradical `𝔫` and `𝔞`-height
`H(g)` (`ParabolicPair.iwasawaHeight`, the `𝔞`-component of `g = k s`, `k ∈ K`,
`s ∈ Z_G(A) N`). Let `μ` be a real linear form on `𝔞` with trace dual `H_μ ∈ 𝔞`
(`P.IsTraceDual μ H_μ`: `B(H_μ, H) = μ(H)` for `H ∈ 𝔞`).

## Definitions

- `ParabolicPair.splitLie H`: `H ∈ 𝔞` as an element of the Lie algebra of `G`.
- `ParabolicPair.splitFlow H g t = b_t g b_t⁻¹` with `b_t = exp(t H)`.
- `ParabolicPair.flowVector H g = Ad(κ⁻¹) H`, where `κ = compactPart g` is the chosen
  `K`-factor of `g`.

## Results

Trace form (namespace `RealReductiveGroup`):

- `regularTrace_dagger`: the regular trace is `†`-invariant.
- `traceForm_eq_zero_of_dagger`: `B(H, Z) = 0` if `H† = H` and `Z† = -Z`.
- `traceForm_adjoint_adjoint`: `B` is `Ad(G)`-invariant; `adjoint_mem_pSpace'`: `Ad(k)`
  preserves `𝔭` for `k ∈ K`.
- `traceForm_self_nonneg_of_dagger`, `traceForm_self_pos_of_dagger`: `B(Y, Y) ≥ 0` for
  `Y† = Y`, with equality only for `Y = 0`.

Height along curves and flows (namespace `ParabolicPair`):

- `traceForm_eq_zero_of_mem_rootSpace'`, `traceForm_splitPart_nilradical`: `B(𝔞, 𝔤_α) = 0`
  for roots `α ≠ 0`, hence `B(𝔞, 𝔫) = 0`.
- `hasDerivAt_iwasawaHeight_exp`: for a minimal pair and `X` in the Lie algebra,
  `d/dh μ(H(exp(h X)))` at `h = 0` is `B(H_μ, X)`.
- `splitFlow_add`, `splitFlow_zero`: the flow property.
- `iwasawaHeight_splitFlow`: `μ(H(b_h g b_h⁻¹)) = μ(H(exp(h X))) + μ(H(g)) - h μ(H)` with
  `X = flowVector H g`.
- `hasDerivAt_iwasawaHeight_splitFlow`: `γ(t) = μ(H(b_t g b_t⁻¹))` has derivative
  `B(H_μ, X_t) - B(H_μ, H_μ)`, `X_t = flowVector H_μ (b_t g b_t⁻¹)`.
- `traceForm_flowVector_sub`, `dagger_flowVector_sub`, `traceForm_flowVector_sub_nonpos`:
  this derivative equals `-½ B(X_t - H_μ, X_t - H_μ)`, `X_t - H_μ` is `†`-symmetric, so the
  derivative is `≤ 0`.
- `antitone_iwasawaHeight_splitFlow`: `γ` is antitone.
- `iwasawaHeight_splitFlow_compact_nonpos`: for `k ∈ K` and `t ≥ 0`,
  `μ(H(b_t k b_t⁻¹)) ≤ 0`.
- `iwasawaHeight_splitFlow_le`: if `½ B(X_s - H_μ, X_s - H_μ) ≥ c` for all `s`, then
  `μ(H(b_t g b_t⁻¹)) ≤ μ(H(g)) - c t` for `t ≥ 0`.

## Proofs

`†`-invariance of the trace: the positive trace form `(a, b) ↦ tr(a† b)` is nondegenerate, and
under the induced identification of `𝔸` with its dual, left multiplication by `a†` corresponds to
the transpose of left multiplication by `a`; transposition preserves traces. Then
`B(H, Z) = tr(H Z)` changes sign under `†` when `H† = H`, `Z† = -Z`. Nonnegativity is the
positivity of `†` (`R.dagger_isPositive`) on `Y = Y†`.

Derivative along `exp(h X)`: for a minimal pair `X = Z + A + N` with `Z ∈ 𝔨`, `A ∈ 𝔞`, `N ∈ 𝔫`,
and `exp(h X) = κ(h) exp(H(h)) η(h)` near `h = 0` with `H'(0) = A`
(`ParabolicPair.exists_iwasawaCurve`); so `μ(H(exp(h X)))` has derivative `μ(A) = B(H_μ, A)`,
which equals `B(H_μ, X)` because `B(𝔞, 𝔨) = 0` (`H_μ` is `†`-symmetric, `Z` antisymmetric) and
`B(𝔞, 𝔫) = 0` (for `X ∈ 𝔤_α` and `T ∈ 𝔞` with `α(T) ≠ 0`,
`α(T) B(X, H) = B([T, X], H)`, which by invariance of the trace form is, up to sign,
`B([H, T], X) = 0` since `𝔞` is commutative).

Increment: with `g = κ s`, `b_h g b_h⁻¹ = b_h κ s b_h⁻¹ = κ exp(h X) s b_h⁻¹` with
`X = Ad(κ⁻¹) H`; the `K`-factor drops out, `s b_h⁻¹` contributes `H(g) - h H`
(`ParabolicPair.iwasawaHeight_mul_inducing`). Combined with the flow property, the derivative
of `γ` at `t` is the derivative at `0` of `μ(H(exp(h X_t)))` minus `μ(H_μ) = B(H_μ, H_μ)`.
Since `X_t = Ad(κ⁻¹) H_μ` with `κ ∈ K`, `B(X_t, X_t) = B(H_μ, H_μ)`, so
`B(H_μ, X_t) - B(H_μ, H_μ) = -½ B(X_t - H_μ, X_t - H_μ)`. Monotonicity follows from the
mean value theorem (`antitone_of_hasDerivAt_nonpos`), and the uniform bound by applying it to
`γ(t) + c t`. On `K`, `γ(0) = H(k) = 0`.

## Source

This monotonicity argument is not the route of Wallach, *Real Reductive Groups I* (1988),
§5.3 (printed pp. 144–148), which controls the asymptotics of matrix coefficients of
`I_{P,σ,ν}` along `exp(t H)` through the intertwining integral over `N̄` (Lemma 5.3.1 and
Theorem 5.3.4). Here the same asymptotics are obtained in the compact picture by dominated
convergence, and this module supplies the domination: the height of `b_t k b_t⁻¹` is
nonincreasing in `t`.
