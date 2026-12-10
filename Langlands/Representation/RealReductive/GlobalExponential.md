# The isometries `exp X` of a skew series for all `X`

Module: `Langlands.Representation.RealReductive.GlobalExponential`.

The module has two parts.

## Part 1: `Ug X` for a skew series (namespace `Langlands.Analysis.OperatorExp.SkewSeries`)

Let `S : SkewSeries L V H` be a skew series (`Langlands.Analysis.SkewExponential`) on a
finite-dimensional real normed space `L`, with values in a complex Hilbert space `H`. Its
isometries `S.U Z` are defined by the exponential series for `S.R ‖Z‖ < 1`. Part 1 extends
them to all of `L`.

### Definitions

- `Uc Z`: `S.U Z` as a continuous linear operator (`Uc_apply`).
- `nG X = ⌈S.R ‖X‖⌉ + 1` (`lt_nG`: `S.R ‖X‖ < nG X`), and
  `Ug X = Uc (X / nG X) ^ nG X`.

### Main results

- `Uc_pow_apply`: for `S.R ‖Z‖ m < 1`, `Uc Z ^ m = Uc (m Z)`, from the one-parameter law
  `SkewSeries.U_smul_comp`. `Uc_pow_eq_mul` (equality of subdivisions): for `n > S.R ‖X‖` and
  `m > 0`, the `n`-factor and `n m`-factor products agree,
  `Uc (X / n) ^ n = Uc (X / (n m)) ^ (n m)`. `Ug_eq`: `Ug X = Uc (X / n) ^ n` for every
  natural number `n > S.R ‖X‖`. `Ug_of_lt_one`: `Ug X = Uc X` when `S.R ‖X‖ < 1`.
  `Ug_zero`: `Ug 0 = 1`.
- Isometry: `norm_Ug_apply`, `inner_Ug` (and `norm_Uc_pow_apply`, `inner_Uc_pow`).
- One-parameter groups: `Ug_smul_mul`, `Ug (s • X) * Ug (t • X) = Ug ((s + t) • X)` for all
  real `s, t`. Hence `Ug_neg_mul`, `Ug_mul_neg`: `Ug (-X)` is the inverse of `Ug X`.
- `hasDerivAt_Ug_smul`: `d/ds Ug (s • X) (ι u) = Ug (t • X) (ι (op X u))` at every `t`.
- `mul_Ug_of_mul_Uc`: if a continuous linear `T` satisfies `T Uc Z = Uc (θ Z) T` whenever
  `S.R ‖Z‖ < 1` and `S.R ‖θ Z‖ < 1`, for a linear `θ : L → L`, then `T Ug X = Ug (θ X) T` for
  all `X`.
- Continuity: `continuousAt_apply_of_isometry` (a family of isometries `F p` with
  `p ↦ F p (ι v)` continuous at `p₀` for every `v` is jointly continuous at `(p₀, y₀)`),
  `continuousAt_U`, `continuousAt_Uc_pow`, and `continuous_Ug`:
  `(X, x) ↦ Ug X x` is jointly continuous on `L × H`.

### Proofs

- `Ug_eq`: for two admissible numbers of factors `n, n'`, both `Uc (X/n)^n` and
  `Uc (X/n')^{n'}` equal `Uc (X/(n n'))^{n n'}` (`Uc_pow_eq_mul`).
- `Ug_smul_mul`: choose a natural number `n > S.R ‖X‖ (|s| + |t|)`. Then `n` exceeds
  `S.R ‖c X‖` for `c = s, t, s + t`, so `Ug_eq` applies to `s X`, `t X` and `(s + t) X` with
  this `n`. With `Z = X / n` we have `S.R ‖Z‖ (|s| + |t|) < 1`, which is the hypothesis of
  `U_smul_comp` for the real parameters `s, t`: `Uc (s Z) Uc (t Z) = Uc ((s + t) Z)`, and
  likewise in the other order, so the two factors commute. Hence
  `Uc (s Z)^n Uc (t Z)^n = (Uc (s Z) Uc (t Z))^n = Uc ((s + t) Z)^n`.
- `hasDerivAt_Ug_smul`: by the one-parameter law, `Ug ((t + h) X) = Ug (t X) Uc (h X)` for
  small `h`. The derivative of `h ↦ Uc (h X) (ι u)` at `0` is `ι (op X u)`
  (`hasDerivAt_U_smul_zero`), and `Ug (t X)` is continuous linear.
- `mul_Ug_of_mul_Uc`: apply the hypothesis to each factor `X/n` of `Ug X = Uc (X/n)^n` and
  `Ug (θ X) = Uc (θ X / n)^n`, with `n` large enough for both.
- `continuousAt_apply_of_isometry`: approximate `y₀` by a vector `ι v` of the dense subspace
  and use that each `F p` is an isometry (an `ε/4` argument). `continuousAt_U`: on
  `ι(V)`, `U Z (ι v)` is the exponential series `S.ser Z v`, which is differentiable in `Z`
  (`hasFDerivAt_opExp`). `continuousAt_Uc_pow` follows by induction on the power. For
  `continuous_Ug`, fix `n > S.R ‖X₀‖`. Then `Ug X = Uc (X/n)^n` for all `X` near `X₀`
  (`Ug_eq`).

## Part 2: the near-diagonal law (namespace `Langlands.RealReductive.GlobalExponential`)

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with Lie algebra
`𝔤 = R.lieAlgebra ⊆ 𝔸`, and `S : SkewSeries 𝔤 V H` a skew series whose bracket is the
commutator of `𝔸`.

### Definitions

- `dl R Y W ∈ 𝔤`: the logarithm `log (exp (-Y) exp W)`, taken through the local inverse of
  `exp` near `0` (`Langlands.LinearLieGroup.expPartialHomeomorph`) and projected to `𝔤`. For `W`
  near `Y` the projection does nothing (`eventually_dl`).

### Main results

- `exp_smul_mul_exp_smul`: `exp (a y) exp (b y) = exp ((a + b) y)` in `𝔸`.
- `exists_nhds_log_mem`: there is a neighbourhood `O` of `1` in `𝔸`, inside the target of the
  local homeomorphism, on which the logarithm of every element of the image of `G` lies in `𝔤`
  (from `R.isExpLieAlgebra`).
- `eventually_dl`, `tendsto_dl`: for `W` near `Y`, `exp (-Y) exp W` lies in the domain of the
  logarithm and `dl R Y W` is its logarithm. Moreover `dl R Y W → 0` as `W → Y`.
- `eventually_Ug_eq` (near-diagonal law): for `W` near `Y`,
  `S.Ug W = S.Ug Y * S.Uc (dl R Y W)`.

### Proof of the near-diagonal law

Let `δ_L` be the radius of the local group law (`LocalGroupLaw.exists_localLaw`). Choose `N`
with `S.R ‖Y‖ < N` and `‖Y‖ / N` small, and for `W` near `Y` put
`c_k(W) = exp (-(k/N) Y) exp ((k/N) W)`, `k = 0, …, N`. For `W` close enough to `Y`, every
`c_k(W)` lies near `1`, so `δ_k = log c_k(W)` is small and lies in `𝔤`. With
`A = Uc (-Y/N)` and `B = Uc (W/N)`, induction on `k` gives `A^k B^k = Uc (δ_k)`. The step
`A^{k+1} B^{k+1} = A Uc(δ_k) B` uses the local group law twice, with
`exp(-Y/N) exp(δ_k) exp(W/N) = c_{k+1}(W)`. For `k = N` this reads
`Ug (-Y) Ug W = Uc (dl R Y W)` (by `Ug_eq`). Multiplying by `Ug Y = Ug (-Y)⁻¹` gives the
claim.
