# The infinitesimal character of flat Kazhdan–Patterson sections

Let `f ∈ 𝓕₀(ω)` be an inducing section of Kazhdan–Patterson for the character `ω` of
`H̃_{n,𝔸} Z̃_𝔸` (`kpEisensteinSections`), and `f_ν = flatBorelFamily p f ν` its flat deformation,
`f_ν(g) = ∏ⱼ ‖tⱼ(g)‖^{νⱼ} f(g)` with `t(g)` the diagonal of an Iwasawa factorization. The module
proves:

- `flatBorelFamily_mem_kpEisensteinSections`: `f_ν ∈ 𝓕₀(ω_ν)` for the twisted character
  `ω_ν = kpEisensteinTwist D c ν ω`.
- `kpEisensteinSections_centerInclusion_eq_smul`: every element `z` of the center of the
  archimedean enveloping algebra acts on all of `𝓕₀(ω)` by one scalar.
- `exists_differentiable_flatBorelFamily_centerInclusion`: for each central `z` there is an
  entire function `χ : ℂʳ → ℂ` with `z · f_ν = χ(ν) f_ν` for every `f ∈ 𝓕₀(ω)` and every `ν`.
- `exists_differentiable_kpEisensteinSeries_centerInclusion`: for `ω` and an exponent `λ` as
  in Kazhdan–Patterson (`IsKPEisensteinCharacter`, `IsKPEisensteinExponent`), the same `χ`
  satisfies in addition `z · E(f_ν) = χ(ν) E(f_ν)` for the Eisenstein series
  `E(f_ν) = kpEisensteinSeries D σ f_ν` whenever `λ + Re ν − ρ` lies in the open dominant Weyl
  chamber, `ρ` the half sum of the positive roots; equivalently
  `(λᵢ + Re νᵢ) − (λᵢ₊₁ + Re νᵢ₊₁) > 1` for consecutive `i` (`IsKPEisensteinDominant`; the
  shifted convention of Kazhdan–Patterson §II.1, p. 109).

This is the Kazhdan–Patterson form of the classical fact that an Eisenstein series induced from
a character of the torus is, in its range of convergence, an eigenfunction of the center of the
enveloping algebra, with an eigencharacter depending holomorphically on the parameter.

The module also contains, in the namespace `Langlands.Covering.GenuineAutomorphic`, the smooth
functions `iwasawaLogHeight a j : x ↦ log ‖tⱼ(a · x)‖` on the archimedean group
(`iwasawaLogHeight_apply`), the description of archimedean slices of `f_ν`
(`isArchimedeanSlice_flatBorelFamily`: if `k` is the slice of `f` at `e`, then
`expMul (iwasawaLogHeight (p e)) ν k` is the slice of `f_ν` at `e`), and the facts that `f_ν` is
continuous for continuous `f` (`continuous_flatBorelFamily_apply`) and archimedean-smooth for
archimedean-smooth `f` (`IsArchimedeanSmooth.flatBorelFamily`).

## Proof as implemented

1. *Slices.* `iwasawaLogHeight a j` is smooth because `x ↦ log ‖tⱼ(pair(x, b))‖` is smooth
   (`log_iwasawaNorm_pair_mem_smoothFunctions`) and `a · ofInfinite x = pair(a_∞ x, a_f)`
   (`adelicGL_mul_ofInfinite_eq_pair`). Writing `f_ν = exp(∑ⱼ νⱼ log ‖tⱼ‖) f`
   (`flatBorelFamily_eq_borelIwasawaHeightCharacter`) gives the slice of `f_ν` at `e` as
   `exp(∑ⱼ νⱼ log ‖tⱼ(p(e) ·)‖) k`, i.e. `expMul (iwasawaLogHeight (p e)) ν k`.
2. *Membership* (`flatBorelFamily_mem_kpEisensteinSections`). Continuity comes from
   `continuous_flatBorelFamily`, smoothness from step 1, finite level from
   `HasFiniteLevel.flatBorelFamily`, invariance under the rational torus from
   `flatBorelFamily_mem_rationalTorusInvariantFunctions`, and the transformation law on the
   lifted power-center torus from `kpFlatBorelFamily_covariance`. For the lifted unipotent
   radicals, an element `u` with `p(u)` upper unipotent does not change the Iwasawa diagonal, so
   `f_ν(u g) = ∏ ‖tⱼ(g)‖^{νⱼ} f(u g) = f_ν(g)`.
3. *Scalar action* (`kpEisensteinSections_centerInclusion_eq_smul`). Evaluation at the identity
   is a common eigenfunctional: `(z · f)(1) = a f(1)` for all `f ∈ 𝓕₀(ω)`
   (`kpEisensteinSections_centerEvaluation`). The space is stable under right translation
   (`kpEisensteinSections_comp_mul_right`), and the derivative of a right translate by `e` is
   the translate of the derivative by `Ad(e⁻¹) z` (`envelopingDerivative_comp_mul_right`),
   which equals `z` because the full archimedean group fixes the center
   (`ArchimedeanGL.envelopingConjugation_centerInclusion`). Hence
   `(z · f)(e) = (z · f(· e))(1) = a f(e)`.
4. *Entire eigenvalue* (`exists_differentiable_flatBorelFamily_centerInclusion`). Let `a(ν)` be
   the scalar of step 3 on `𝓕₀(ω_ν)`. If every `f ∈ 𝓕₀(ω)` vanishes at `1`, then by right
   translation every such `f` is `0`, and `χ = 0` works. Otherwise pick `f₀` with `f₀(1) ≠ 0`
   and its slice `k` at `1`. By step 1, `(z · f₀,ν)(1) = (z · expMul Λ ν k)(1)` with
   `Λ = iwasawaLogHeight (p 1)`, which is entire in `ν`
   (`ArchimedeanGL.differentiable_envelopingAction_expMul`, module
   `ArchimedeanExponentialFamily`), while `f₀,ν(1) = exp(∑ⱼ νⱼ log ‖tⱼ(1)‖) f₀(1)` is entire
   and nowhere zero. So `χ(ν) = (z · f₀,ν)(1) / f₀,ν(1) = a(ν)` is entire, and by steps 2 and 3
   `z · f_ν = χ(ν) f_ν` for every `f ∈ 𝓕₀(ω)`.
5. *Eisenstein series* (`exists_differentiable_kpEisensteinSeries_centerInclusion`). The twisted
   data satisfy the Kazhdan–Patterson hypotheses (`IsKPEisensteinCharacter.twist`,
   `IsKPEisensteinExponent.twist`). Where `λ + Re ν − ρ` lies in the open dominant chamber
   (`IsKPEisensteinDominant`) the action of `z` commutes with the
   absolutely convergent series (`kpEisensteinSeries_hasDifferentialLaw`), so
   `z · E(f_ν) = E(z · f_ν) = E(χ(ν) f_ν) = χ(ν) E(f_ν)`, the last step by `tsum_mul_left`.
