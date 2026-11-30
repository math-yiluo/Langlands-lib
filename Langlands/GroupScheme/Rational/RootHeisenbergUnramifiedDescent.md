# Vector coordinates of integral points of a multipliable root model

Lean module: `Langlands.GroupScheme.Rational.RootHeisenbergUnramifiedDescent`, namespace
`Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm`.

Let `F` be a nonarchimedean local field, `K = F^ur` its maximal unramified extension
(`inertiaFixedField F`) with integers `𝒪` (`fixedFieldIntegers F`). Let `U` be the root group of
a multipliable relative root over `F`, with a Heisenberg normal form `N` and natural vector
coordinates `e`, `e'` in which the cocycle is bilinear. Let `M` be an integral model of `U` over
`𝒪_F` whose integral points over `𝒪` (`M.baseChangeUnramified`) are those of the model `D.model`
of adapted chart data `D` over `𝒪` (module `RootHeisenbergAdaptedModel`). The main result says
that every `x₀ ∈ Fᵈ` lying in `B_V 𝒪ᵈ` is the vector chart coordinate of an `𝒪_F`-point of `M`.

This is a Galois descent from `K` to `F` for the integral points of a root group model, in the
spirit of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Fact 2.10.16 and §9.4.
The proof uses the coset descent lemma `MaximalUnramified.exists_fixed_mul_of_unitSquare_scaling`
(module `UnramifiedTraceCosetDescent`). The formulation is internal to the Library.

## Contents

- `matrixVec_smul`: `matrixVec M (c • a) = c • matrixVec M a`.
- `AdaptedChart.mem_integralPoints_iff_of_chartVec_eq_zero`: a rational point of `U_K` with
  vanishing vector chart coordinates is an integral point of `D.model` iff its central chart
  coordinates are `B_W b` with `b ∈ 𝒪ᵐ`. The quadratic correction vanishes at `0`.
- `exists_mem_integralPoints_ratVec_eq he he' hb M D hpts x₀ a₀ ha₀`: if `x₀ ∈ Fᵈ` satisfies
  `x₀ = B_V a₀` in `Kᵈ` with `a₀ ∈ 𝒪ᵈ` (`ha₀`), there is `g ∈ M(𝒪_F)` with `ratVec g = x₀`.

## Proof of the main result

Let `B` be the subgroup of integral points of `D.model` with vanishing vector chart
coordinates. The central chart coordinates `chartCenter` are additive and injective on `B`
(`chartCenter_mul_of_chartVec_eq_zero`, `eq_of_chartVec_eq_of_chartCenter_eq`) and
`Aut(K/F)`-semilinear (`chartCenter_rationalConjugate`). Their image is stable under squares of
units of `𝒪`, by `mem_integralPoints_iff_of_chartVec_eq_zero`. Galois conjugation preserves
the integral points of `M.baseChangeUnramified`
(`mem_baseChangeUnramified_integralPoints_rationalConjugate_iff`), hence those of `D.model`, and
so it preserves `B`.

The integral point `w₀` of `D.model` with coordinates `(a₀, 0)` (`AdaptedChart.exists_section`)
has vector chart coordinate `x₀` (`AdaptedChart.chartVec_integralPointMap`). Since `x₀` is
`F`-rational, `w₀⁻¹ σ(w₀) ∈ B` for every `σ`. Also `w₀` is fixed by an open subgroup
(`exists_finite_fixing_rationalPoint`). The coset descent lemma gives `b ∈ B` with `w₀ b` fixed
by `Aut(K/F)`. So `w₀ b` is the extension of an `F`-point `g`
(`exists_rationalExtend_eq_of_fixed_of_isGalois`). This `g` lies in `M(𝒪_F)` by
`mem_integralPoints_rationalExtend_iff_unramified`. Its vector chart coordinate is `x₀`, by
`chartVec_rationalExtend` and `chartVec b = 0`.
