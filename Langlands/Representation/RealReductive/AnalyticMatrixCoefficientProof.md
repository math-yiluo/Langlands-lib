# Proof of `AnalyticMatrixCoefficientStatement`

Module: `Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof`.

`analyticMatrixCoefficient : AnalyticMatrixCoefficientStatement` proves the statement of
`Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement` in full: for every
linear real reductive group `R : RealReductiveGroup 𝔸 G` with `K = R.maximalCompact`, every
Fréchet representation `π` of `G` and every Harish-Chandra module `(ρ, dπ)` of `π` on
`harishChandraSpace R π`,

- (a) for a `Z(𝔤_ℂ)`-finite vector `v` of the Harish-Chandra space, a continuous linear
  functional `ℓ`, `x ∈ G` and a real-linear map `L : ℝ^d → 𝔤`, the function
  `t ↦ ℓ(π(x exp (L t)) v)` is real analytic at `0`;
- (b) for a second Fréchet representation `π'`, a subspace `X` and a linear map `T` as in the
  statement, `ℓ(π(k) w) = ℓ'(π'(k) T w)` for all `k ∈ K`, `w ∈ X` implies
  `ℓ(π(x) w) = ℓ'(π'(x) T w)` for all `x ∈ G`, `w ∈ X`.

Sources: N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, 3.4.9 (printed p. 85)
and Theorem 3.4.11 with its proof (printed pp. 85–86). Wallach works with Hilbert
representations; he shows that the coefficient of a `K`-finite vector on which the Casimir
operator acts finitely satisfies `p(Δ) f = 0` for the elliptic operator `Δ = C − 2 C_K`, and
he deduces Theorem 3.4.11 from the analyticity of coefficients on the identity component `G⁰`
and `G = K G⁰`. The proof here differs as follows.

- The carriers are Fréchet spaces. The elliptic operator is the sum of squares
  `Δ = ∑ₐ dπ(1 ⊗ Yₐ)²` of a basis orthonormal for the trace form and adapted to `𝔤 = 𝔨₀ ⊕ 𝔭`;
  it differs from the image of the Casimir element by twice the sum of squares over the
  `𝔨₀`-part of the basis.
- In (b), `G = K exp 𝔭` (the Cartan decomposition `cartanDecomposition` of
  `Langlands.Representation.RealReductive.CartanDecompositionProof`) replaces `G = K G⁰`, and
  the identity theorem is used for real analytic functions of one real variable, along
  `t ↦ k exp (t Z)`.
- No admissibility is assumed. In (b) the hypotheses that `X` is `ρ(K)`-stable and that `T`
  intertwines `ρ` with `π'` on `K` are not used, and `π'` carries no Harish-Chandra module
  structure: only the Lie derivatives of the vectors `T w` enter.

## Where the parts are proved

- `exists_poly_laplacian_of_isEnvelopingCenterFinite`
  (`Langlands.Representation.RealReductive.EnvelopingCenterLaplacian`): a `Z(𝔤_ℂ)`-finite
  vector `v` of a `(𝔤, K)`-module satisfies `∑_{j ≤ m} cⱼ Δʲ v = 0` with `c_m ≠ 0`, for the
  adapted orthonormal basis `Y` of `exists_adapted_orthonormal_basis`
  (`Langlands.Representation.RealReductive.CasimirElement`).
- `analyticAt_wordVectorFun_nil` (`Langlands.Representation.RealReductive.WordVectorAnalytic`):
  for a family `φ` of word vectors satisfying the corresponding relation, the coefficient
  `s ↦ F (π(exp (s₀ Y₀) ⋯ exp (s_{N-1} Y_{N-1})) φ [])` is real analytic at `0`.
- `exists_analyticAt_productChart_inverse`
  (`Langlands.Representation.RealReductive.ProductChartInverse`): near `0`,
  `exp (∑ᵢ zᵢ Yᵢ) = exp (ψ(z)₀ Y₀) ⋯ exp (ψ(z)_{N-1} Y_{N-1})` for a map `ψ` real analytic at
  `0` with `ψ 0 = 0`.

## Main results of this module

- `RealReductiveGroup.analyticAt_wordVector_mul_exp`: under the hypotheses of
  `analyticAt_wordVectorFun_nil`, `t ↦ F (π(x exp (L t)) φ [])` is real analytic at `0` for
  every `x ∈ G` and every real-linear `L : E → 𝔤` on a finite-dimensional real normed space.
  Proof: replace `F` by `F ∘ π(x)`; then the function is, near `0`, the analytic coefficient of
  `analyticAt_wordVectorFun_nil` composed with the analytic map `ψ ∘ C`, where `C t` is the
  coordinate vector of `L t` in the basis `Y`, by `exists_analyticAt_productChart_inverse`.
- `RealReductiveGroup.hasDerivAt_coeff_mul_exp_smul`: if `u'` is the Lie derivative of `u`
  along `Z`, then `t ↦ f (π(y exp (t Z)) u)` has derivative `f (π(y exp (t Z)) u')` at every
  `t` (from the Library lemma `RealReductiveGroup.hasDerivAt_mul_exp_smul`).
- `RealReductiveGroup.analyticAt_mul_exp_of_hasLieDerivative`: let `(ρ, dπ)` be a
  `(𝔤, K)`-module on `V` (`R.IsGKModule ρ dπ`), `U ⊆ V` a subspace stable under every
  `dπ(1 ⊗ X)`, and `S : V → π.Space` a complex-linear map such that, for `u ∈ U`,
  `S (dπ(1 ⊗ X) u)` is the Lie derivative of `S u` along `X`. For a `Z(𝔤_ℂ)`-finite `v ∈ U`,
  `t ↦ F (π(x exp (L t)) S v)` is real analytic at `0`. Proof: take the adapted basis `Y` and
  the relation `∑ cⱼ Δʲ v = 0`; the vectors `φ w = S (dπ(1 ⊗ Y_{w₀}) ⋯ dπ(1 ⊗ Y_{w_last}) v)`
  form a family of word vectors (expand `dπ(1 ⊗ X)` in the basis `Y`, `dπ_one_tmul_sum`), and
  applying `S` to the relation gives the relation for `φ`, since the sum over squared words of
  length `j` is `S (Δʲ v)` (`Langlands.Analysis.sum_mul_self_pow_eq_sum_squareWord`). Conclude
  by `analyticAt_wordVector_mul_exp`.
- `RealReductiveGroup.analyticAt_mul_exp_smul_of_hasLieDerivative`: in the same situation,
  `t ↦ F (π(x exp (t Z)) S v)` is real analytic at every `t₀ ∈ ℝ` (apply the previous result
  at `x exp (t₀ Z)` with `L s = s Z`, using `exp ((t − t₀) Z + t₀ Z) = exp (t₀ Z) exp ((t − t₀) Z)`).
- `analyticMatrixCoefficient`: the statement.

## Proof of the statement

(a) Apply `analyticAt_mul_exp_of_hasLieDerivative` with `U` the whole Harish-Chandra space and
`S` its inclusion into `π.Space`; the compatibility of `S` with Lie derivatives is
`hasLieDerivativeFrechet_dπ`, which holds because `dπ(1 ⊗ X)` is the Lie derivative
`lieDerivativeFrechet R π X` on smooth vectors.

(b) For `w ∈ X`, the vectors `T u`, `u ∈ X`, are smooth for `π'`, so the hypothesis
`T (dπ(1 ⊗ Y) u) = lieDerivativeFrechet R π' Y (T u)` says that `T (dπ(1 ⊗ Y) u)` is the Lie
derivative of `T u` along `Y` (`mem_smoothVectorsFrechet_iff`). Write `x = k exp Z` with
`k ∈ K`, `Z ∈ 𝔭` (surjectivity of `R.cartanMap`) and put, for `u` in the Harish-Chandra space,

`φ u (t) = ℓ(π(k exp (t Z)) u) − ℓ'(π'(k exp (t Z)) T u)`.

With `D = dπ(1 ⊗ Z)`, which preserves `X`, `hasDerivAt_coeff_mul_exp_smul` gives
`(φ u)' = φ (D u)` for `u ∈ X`, hence the `n`-th derivative of `φ w` is `φ (Dⁿ w)`. At `t = 0`
this is `ℓ(π(k) Dⁿ w) − ℓ'(π'(k) T Dⁿ w) = 0` by hypothesis, as `Dⁿ w ∈ X`. The function `φ w`
is real analytic on all of `ℝ`: its first term by `analyticAt_mul_exp_smul_of_hasLieDerivative`
for `π` (with `U` the whole space and `S` the inclusion) and its second term by the same result
for `π'` (with `U = X` and `S = ι' ∘ T`, `ι'` the inclusion of the Harish-Chandra space of
`π'`), using that `w` is `Z(𝔤_ℂ)`-finite. Its order of vanishing at `0` is therefore infinite
(`natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`), so it vanishes identically on the
connected set `ℝ` (`AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero`). Its value at `t = 1`
is `ℓ(π(x) w) − ℓ'(π'(x) T w)`.

## Modules of the proof

- `Langlands.Representation.RealReductive.CasimirElement`: adapted orthonormal bases and the
  Casimir element of `U(𝔤_ℂ)`, which is central.
- `Langlands.Representation.RealReductive.EnvelopingCenterLaplacian`: `Z(𝔤_ℂ)`-finite vectors
  are annihilated by a nonzero polynomial in the Laplacian `Δ`.
- `Langlands.Representation.RealReductive.WordVectorAnalytic`: elliptic regularity for
  families of word vectors in the coordinates `exp (s₀ Y₀) ⋯ exp (s_{N-1} Y_{N-1})`.
- `Langlands.Representation.RealReductive.ProductChartInverse`: analytic passage from these
  coordinates to exponential coordinates.
- `Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof` (this module): the
  transported analyticity results and the statement.
