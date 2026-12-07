# Absolute convergence of intertwining integrals from one growth exponent

`exists_integrable_intertwiningIntegrand` concerns `F = ℝ` or `ℂ` with its
Borel σ-algebra and a block permutation `σ`. It assumes two hypotheses:

- `BlockUniformModerateGrowthFor F`: one growth exponent for all `K`-finite
  functions of each irreducible admissible block. It is defined in
  `Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs`.
- `IntertwiningMajorantIntegrabilityFor F`: for every growth exponent `c₀`
  there is a threshold `c` such that every continuous majorant
  `Φ` with `|Φ(m u k)| ≤ ∏_i |det m_i|^{λ_i + ρ_i} ‖m‖_H^{c₀}`
  has an integrable intertwining integrand when `λ_i − λ_j > c` on the
  inversions of `σ`. It is defined in
  `Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceInputs`.

Under these hypotheses, for irreducible admissible blocks `π` and an additive
Haar measure `μ`, there is one threshold `c` with the following property. For
every `s` with `Re(s_i − s_j) > c` on the inversions of `σ`, every `K`-finite
`f ∈ I(π, s)` and every `g ∈ GL_N(F)`, the function
`x ↦ f(w_σ⁻¹ n_σ(x) g)` is integrable for the product of the coordinate
measures.

The threshold does not depend on `f`. Composing presentations needs this: the
presentations of the two factors give no control of `∫ |f|`.

## Proof

`exists_uniform_inducedGrowth` (`CompositionGrowth`) gives an exponent `c₀`,
independent of `s` and `f`. The majorant hypothesis for `σ` and `c₀` gives the
threshold `c`. For given `s` and `f`, the growth bound
`|f(m u k)| ≤ C ∏_i |det m_i|^{Re s_i + ρ_i} ‖m‖_H^{c₀}` shows that
`Φ = (C + 1)⁻¹ |f|` is a continuous majorant for `λ_i = Re s_i`. Its integrand
is therefore integrable, hence so is `|f(w_σ⁻¹ n_σ(x) g)|`. The integrand
`f(w_σ⁻¹ n_σ(x) g)` is continuous, by `continuous_inversionRadical`
(`CompositionGeometry`), so it is integrable.
