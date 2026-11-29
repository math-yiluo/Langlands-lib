# Hilbert–Schmidt smoothing into the weighted space

Module `Langlands.Global.AdelicTemperedHilbertSchmidt` proves that, under a summability condition
on the logarithmic height `σ = rationalLogHeight F G rho` of `[G] = G(F) \ G(𝔸)`, the operator
`F ↦ σ^{-m} R(φ) F` on `L²([G])` is Hilbert–Schmidt for every bounded measurable compactly
supported `φ` on `G(𝔸)`. Here `R` is the right regular representation
(`rationalQuotientL2RightAction`) and `R(φ) F = ∫ φ(g) R(g) F dg` (Bochner integral, Haar
measure). In the weighted model of `Langlands.Global.AdelicTemperedWeightedAction` this says that
`R(φ) : L²([G]) → L²([G], σ^{-2m})` is Hilbert–Schmidt.

## Main theorem

`isHilbertSchmidt_heightInverse_integrated hG rho m hm φ hφm hφb hφc`: for connected reductive
`G`, if for every compact `C ⊆ G(𝔸)`

`∫⁻_{[G]} #{q ∈ G(F) : y.out⁻¹ q y.out ∈ C} · (σ(y)^{2m})⁻¹ dy < ∞`,

then for every bounded measurable compactly supported `φ` there is a bounded operator `T` on
`L²([G])` with `T F = σ^{-m} · ∫ φ(g) R(g) F dg` for all `F`, and `T` is Hilbert–Schmidt
(`Langlands.Analysis.OperatorIdeals.IsHilbertSchmidt`). The hypothesis is the conclusion of
`Langlands.Global.RationalQuotientSummableLogHeightStatement` (module
`Langlands.Global.AdelicTemperedComponentInputs`).

## Auxiliary declarations

- `quasiMeasurePreserving_mk`: the projection `G(𝔸) → [G]` pulls null sets back to null sets.
- `encard_rational_mul_inv_ne_top`: `#(G(F) ∩ C C⁻¹) < ∞` for compact `C`.
- `memLp_pullback`, `pullbackLinear`, `norm_pullbackLinear_le`, `pullbackOp`, `coeFn_pullbackOp`:
  for compact `C`, `F ↦ 1_C · (F ∘ pr)` is a bounded operator `L²([G]) → L²(G(𝔸))` of norm at
  most `#(G(F) ∩ C C⁻¹)^{1/2}` (from `eLpNorm_pullback_le_encard` of
  `Langlands.Global.RationalQuotientUnfolding`).
- `tsum_conj_out`: `∑_{q ∈ G(F)} f((G(F) x).out⁻¹ q (G(F) x).out) = ∑_{q ∈ G(F)} f(x⁻¹ q x)`.
- `encard_conj_eq_tsum`: `#{q ∈ G(F) : x⁻¹ q x ∈ C} = ∑_{q ∈ G(F)} 1_C(x⁻¹ q x)`.
- `measurable_conjugationCount`: for closed `C`, `y ↦ #{q ∈ G(F) : y.out⁻¹ q y.out ∈ C}` is
  measurable on `[G]`.
- `mem_translate_mul_inv_iff`, `encard_translate_mul_inv`: `q ∈ (x K)(x K)⁻¹` if and only if
  `x⁻¹ q x ∈ K K⁻¹`, so `#(G(F) ∩ (x K)(x K)⁻¹) = #{q ∈ G(F) : x⁻¹ q x ∈ K K⁻¹}`.

## Proof of the main theorem

Let `K` be the (compact) support of `φ`. `T` is multiplication by `σ^{-m}` composed with the
Library's `integratedIsometricAction` for `R` and `φ`; the identity `T F = σ^{-m} R(φ) F` holds by
definition.

**Evaluation functionals.** For `y ∈ [G]` put `x = y.out`, `φ_x(b) = φ(x⁻¹ b)` (in `L²(G(𝔸))`,
with `‖φ_x‖₂ = ‖φ‖₂` by left invariance of Haar measure) and `C_x = x K` (compact). Define the
bounded functional

`k(y) F = σ(y)^{-m} ⟨conj φ_x, 1_{C_x} (F ∘ pr)⟩ = σ(y)^{-m} ∫ φ(x⁻¹ b) 1_{C_x}(b) F(G(F) b) db`.

**Representation.** For every `F`, `(T F)(y) = k(y) F` for almost every `y`: the Library's
`Langlands.Analysis.integratedTranslationPointwise` (with the right action of `G(𝔸)` on `[G]`,
which preserves the measure for connected reductive `G`) gives
`(R(φ) F)(y) = ∫ φ(g) F(y g) dg` almost everywhere. Since `y g = G(F)(x g)`, the substitution
`b = x g` (`integral_mul_left_eq_self`) turns this into `∫ φ(x⁻¹ b) F(G(F) b) db`; the factor
`1_{C_x}` can be inserted because `φ(x⁻¹ b) ≠ 0` forces `b ∈ x K`; and
`integral_mul_eq_inner` of `Langlands.Analysis.LocalConvolutionContinuity` writes the integral as
the inner product.

**Bound.** By Cauchy–Schwarz and the norm of the pullback operator,
`‖k(y)‖ ≤ σ(y)^{-m} ‖φ‖₂ #(G(F) ∩ C_x C_x⁻¹)^{1/2}`, and by `encard_translate_mul_inv` the count
is `N(y) = #{q ∈ G(F) : y.out⁻¹ q y.out ∈ K K⁻¹}`. Hence

`‖k(y)‖² ≤ g(y) := ‖φ‖₂² · N(y) (σ(y)^{2m})⁻¹`.

**Integrability.** `N` is measurable (`measurable_conjugationCount`, `K K⁻¹` being compact hence
closed) and so is `σ`; the hypothesis with `C = K K⁻¹` makes `∫⁻ N σ^{-2m}` finite, so `g` is
integrable (`integrable_toReal_of_lintegral_ne_top`).

The Library's `Langlands.Analysis.OperatorIdeals.hilbertSchmidtDominatedEvaluation` (an operator
into `L²` represented almost everywhere by evaluation functionals whose squared norms are dominated
by an integrable function is Hilbert–Schmidt) concludes.

Measurability of `N`: by `encard_conj_eq_tsum` and `tsum_conj_out`, the pullback of `N` to `G(𝔸)`
is `x ↦ ∑_{q ∈ G(F)} 1_C(x⁻¹ q x)`, a countable sum of measurable functions (`G(F)` is countable);
`measurable_from_quotient` transfers measurability to `[G]`. `tsum_conj_out` holds because
`(G(F) x).out = q₀ x` with `q₀ ∈ G(F)` and conjugation by `q₀` permutes `G(F)`.

## Provenance

The kernel of `R(φ)` on `Γ \ G` is `K_φ(x, y) = ∑_{q ∈ Γ} φ(x⁻¹ q y)`, and `R(φ)` is
Hilbert–Schmidt into a weighted space as soon as the weight is summable: J. Bernstein, *On the
support of Plancherel measure*, 1988 (literature `bernstein-1988-support-plancherel`), §3.2
(Theorem: for a summable weight `w`, the natural map is fine) and §3.3 (Criterion: `w` is summable
if and only if `∫ w⁻¹ dm_X < ∞` for the standard measure `m_X`); P. Delorme, *On the spectral
theorem of Langlands*, 2023 (literature `delorme-2023-spectral-theorem-langlands`), (2.10) and
Remark 3.4. The present proof uses the counting form of the standard measure
(`#{q : x⁻¹ q x ∈ C}` in place of `μ_X(B x)⁻¹`) and the evaluation-functional criterion instead of
the kernel; the route is derived.
