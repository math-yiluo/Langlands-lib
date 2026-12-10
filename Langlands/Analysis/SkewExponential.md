# Unitary exponentials of a skew family of operators with factorial growth

Module: `Langlands.Analysis.SkewExponential`.

This module specializes the abstract exponential series of
`Langlands.Analysis.OperatorExponential` to the situation of Harish-Chandra's construction of a
unitary globalization (N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, 6.A.4):
a Lie algebra acting by skew operators on a dense subspace of a Hilbert space, with a factorial
bound for words (an extension of the bound for powers in Wallach's Lemma 6.A.4.1, printed
pp. 220–221). It constructs the isometries `exp(Z)` for small
`Z` and proves the local one-parameter law along lines. It does not prove the factorial bound;
that is the field `bound` of the structure below.

## The structure `SkewSeries L V H`

`L` is a real normed space, `V` a complex vector space and `H` a complex inner product space.
The fields are

- `ι : V →ₗ[ℂ] H` with dense range (`denseRange`);
- `op : L →ₗ[ℝ] Module.End ℂ V`, a real-linear family of complex-linear operators;
- `br : L →ₗ[ℝ] L →ₗ[ℝ] L` with `br X X = 0` (`br_self`) and
  `op (br X Y) = op X op Y − op Y op X` (`op_br`);
- `skew`: `⟪ι (op X u), ι u'⟫ = −⟪ι u, ι (op X u')⟫`;
- `R > 0` and `bound : FactorialBound (ι.restrictScalars ℝ) (realOp op) R`, the uniform
  factorial bound of `OperatorExponential` for the real-linear operators `realOp op` underlying
  `op`.

No Jacobi identity is required.

## Results

For `S : SkewSeries L V H` (with `H` complete wherever the series is summed):

- `ser Z v = ∑ₙ (n!)⁻¹ ι (op Z ^ n v)` (the series `opExp` of `OperatorExponential`);
  `hasSum_ser` for `R ‖Z‖ < 1`, `ser_zero : ser 0 v = ι v`.
- `ser_add`, `ser_smul`, `serLin`: for `R ‖Z‖ < 1`, `ser Z` is complex-linear in `v`
  (term-by-term, by uniqueness of sums).
- `norm_ser`: `‖ser Z v‖ = ‖ι v‖` for `R ‖Z‖ < 1`. This is `inner_opExp_opExp` of
  `OperatorExponential` for the underlying real inner product, whose skewness hypothesis is
  the real part of `skew`.
- `U Z : H →ₗᵢ[ℂ] H`: for `R ‖Z‖ < 1`, the extension from the dense image of `ι` of the
  linear isometry of `ι(V)` induced by `serLin`, which preserves the norm pulled back by `ι`
  (Mathlib's `LinearMap.extendOfIsometry`, applied with `norm_ser`); the identity otherwise. `U_ι`:
  `U Z (ι v) = ser Z v` for `R ‖Z‖ < 1`; `inner_U`; `U_zero_apply : U 0 = id`; `ext_ι`: two
  continuous maps that agree on `ι V` agree.
- `realOp`, `realOp_apply`, `realOp_pow_apply`, `realOp_br`: the real-linear operators
  underlying `op`.
- `psi_eq_self`: `psi θ Δ = Δ` when `θ Δ = 0` (only the term `m = 0` of the series `psi` of
  `OperatorExponential` survives).

For finite-dimensional `L`:

- `hasDerivAt_ser_smul`: if `R ‖t Z‖ < 1`, the derivative of `s ↦ ser (s Z) v` at `t` is
  `ser (t Z) (op Z v)`. Proof: `hasDerivAt_opExp_comp` of `OperatorExponential` for the curve
  `μ(s) = s Z`, with `θ = br(·, t Z)`; since `θ Z = br Z (t Z) = 0`, `psi θ Z = Z` by
  `psi_eq_self`.
- `norm_smul_lt`: if `R ‖Z‖ τ < 1` and `|s| ≤ τ` then `R ‖s Z‖ < 1`.
- `U_ser_smul` (**one-parameter law on `ι V`**): for `0 ≤ t` and `R ‖Z‖ (|s| + t) < 1`,
  `U (s Z) (ser (t Z) v) = ser ((s + t) Z) v`. Proof: put
  `D(τ) u = U (s Z) (ser (τ Z) u) − ser ((s + τ) Z) u`. By `hasDerivAt_ser_smul` (and the
  derivative of the continuous linear map `U (s Z)`), `τ ↦ D(τ) u` has derivative
  `D(τ)(op Z u)` on `[0, t]`; `D(0) = 0` by `U_ι`, and `‖D(τ) u‖ ≤ 2 ‖ι u‖` by `norm_ser`.
  The uniqueness lemma `eq_zero_of_hasDerivAt_op` of `OperatorExponential` (an iterated Taylor
  estimate using the factorial bound) gives `D(t) = 0`.
- `U_smul_comp` (**one-parameter law**): if `R ‖Z‖ (|s| + |t|) < 1` then
  `U (s Z) ∘ U (t Z) = U ((s + t) Z)`. Both sides are continuous, so it suffices to check on
  `ι V`, which is `U_ser_smul` for `t ≥ 0` and `U_ser_smul` for `−Z` when `t < 0`.
- `U_neg_U`: `U (−Z) ∘ U Z = id` if `2 R ‖Z‖ < 1`; hence `U Z` is unitary for such `Z`.
- `hasDerivAt_U_smul_zero`: the derivative of `t ↦ U (t Z) (ι v)` at `0` is `ι (op Z v)`;
  near `0` this function equals `t ↦ ser (t Z) v`, and `hasDerivAt_ser_smul` applies.
- `hasDerivAt_U_curve`: along a differentiable curve `μ` with `R ‖μ t‖ < 1` and
  `psi (br(·, μ t)) (μ' t) = Y`, the derivative of `s ↦ U (μ s) (ι v)` at `t` is
  `U (μ t) (ι (op Y v))`. Proof: near `t` the function is `s ↦ ser (μ s) v`. The chain rule
  `hasDerivAt_opExp_comp` with the `dexp` formula of `OperatorExponential` gives the derivative
  `ser (μ t) (op (psi θ (μ' t)) v)` for `θ = br(·, μ t)`. The operator identity required
  there is `op_br`.
- `U_comp_of_curve` (**composition along a curve**): let `μ` be a differentiable curve on
  `[0, T]` with `μ 0 = X`, `R ‖μ s‖ < 1` and `psi (br(·, μ s)) (μ' s) = Y`, and let
  `R ‖Y‖ T < 1`. Then `U X ∘ U (T Y) = U (μ T)`. Proof: on `ι V` put
  `D(s) u = U X (U (s Y) (ι u)) - U (μ s) (ι u)`. By `hasDerivAt_U_smul` and
  `hasDerivAt_U_curve`, `D'(s) u = D(s) (op Y u)`. Also `D(0) = 0` and
  `‖D(s) u‖ ≤ 2 ‖ι u‖`, so `eq_zero_of_hasDerivAt_op` gives `D(T) = 0`, and `ext_ι` extends
  this from `ι V` to `H`.
- Small helpers: `word_realOp_apply` (words in `realOp op` are words in `op`), `ι_pow`,
  `serLin_apply`.
