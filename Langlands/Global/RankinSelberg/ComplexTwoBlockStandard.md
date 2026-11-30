# Standard sections of `GL_N(ℂ)` on the two-block Levi

Module `Langlands.Global.RankinSelberg.ComplexTwoBlockStandard`, namespace
`Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockStandard`. It states no `Prop`-valued
statement.

- `rhoVec n i = (n - 1)/2 - i`, and `standardSection p φ = extension (p + rhoVec n) φ`
  (`standardSection_eq_extension`). `standardSection_iwasawa` evaluates a standard section on
  `diag(a) u κ` as `exp(∑_l (p_l + ρ_l) log ‖a_l‖²) φ(diag(a/|a|) κ)`.
- `standardSection_upper_mul`: standard sections are left invariant under the upper unipotent
  group.
- `Langlands.Archimedean.ComplexMaximalParabolicIntegration.det_upperUnipotent`, `norm_det_iwasawa`, `log_normSq_det_iwasawa`: `|det(diag(a) u κ)| = ∏ |a_l|`.
- `twistExponent q₁ q₂ s` is the exponent of `GL_N` equal to `q₁ + s (t+1)/N` on the first block
  and `q₂ - s (r+1)/N` on the second; `sum_twistExponent` computes the radial exponent of the
  twisted standard section on block diagonal radial factors.
- **Block formula** `standardSection_twist_leviOf_mul`: if
  `φ(diag(x', y') κ) = ∑_{i ∈ F} α_i(x') β_i(y')` for all unitary `x'`, `y'`, then
  `SS_N(twistExponent q₁ q₂ s, φ)(diag(x, y) κ) =
    exp((s/N) log δ_P(x, y)) · δ_P(x, y)^(1/2) · ∑_i SS(q₁, α_i)(x) · SS(q₂, β_i)(y)`.
  The proof writes `x`, `y` in Iwasawa form, so that `diag(x, y) κ` is in Iwasawa form with
  diagonal `join a₁ a₂`. The half sum of positive roots of `GL_N` is `ρ¹_i + (t+1)/2` on the first
  block and `ρ²_j - (r+1)/2` on the second (`rhoVec_inl`, `rhoVec_inr`), and
  `log δ_P(x, y) = (t+1) ∑ log|a₁|² - (r+1) ∑ log|a₂|²` (`log_leviModulus_leviOf`). Comparing
  exponents gives the formula.

The block formula is the induction-in-stages identity behind the comparison of the
principal-series Jacquet functional with the induced Whittaker functional (Shahidi, *On certain
L-functions*, Amer. J. Math. 103 (1981), p. 333, the identity
`I(ν₀ + ν̃, η₀) = Ind(I_M(ν₀, η₀) ⊗ e^{⟨ν, H⟩})` before Proposition 3.2); here it is proved directly
for standard sections.
