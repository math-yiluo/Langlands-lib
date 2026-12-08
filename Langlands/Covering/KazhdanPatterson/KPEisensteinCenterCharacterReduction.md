# The infinitesimal character of the continued Kazhdan–Patterson Eisenstein series from the Fréchet continuation

The proposition `KPEisensteinCenterCharacterReductionStatement` states that
`KPCoverFrechetContinuationStatement` and `CoverUniformGrowthTaylorStatement` (at the universe
`max u w` of the cover) together imply `KPEisensteinCenterCharacterStatement`; the theorem
`kpEisensteinCenterCharacterReduction` proves it, through
`kpEisensteinCenterCharacter_of_inputs`.

`KPEisensteinCenterCharacterStatement` asks: for a continuation `Eis ν f` of the
Kazhdan–Patterson Eisenstein series on an open set `U` (the series of the flat family `f_ν`
wherever `λ + Re ν − ρ` lies in the open dominant Weyl chamber, `ρ` the half sum of the positive
roots, that is `(λᵢ + Re νᵢ) − (λᵢ₊₁ + Re νᵢ₊₁) > 1` for consecutive `i`, as in
`IsKPEisensteinDominant` and Kazhdan–Patterson §II.1, p. 109; meromorphic in `ν` with domain of
holomorphy `U`), every element `z` of the center of the archimedean enveloping algebra has an
entire `χ` with `z · Eis ν f = χ(ν) Eis ν f` for all `f ∈ 𝓕₀(ω)` and `ν ∈ U`. The first input
is, near every point, a meromorphic representative of `ν ↦ Eis ν f` with values in a Fréchet
space of functions of uniform moderate growth. Bernstein–Lapid's Corollary at the end of §8.6
is the model for this hypothesis, for linear groups with `K`-finite inducing data. Here the
hypothesis is kept as stated in `KPCoverFrechetContinuationStatement`, for arbitrary admissible
Kazhdan–Patterson cover data and smooth finite-level sections. The second input is that Taylor
coefficients of weakly holomorphic curves in those spaces lie in the space. The entire function
`χ` is the one of `exists_differentiable_kpEisensteinSeries_centerInclusion` (module
`KPEisensteinFlatCenterCharacter`), by which `z` acts on the flat sections and, where
`λ + Re ν − ρ` is in the open dominant chamber, on their Eisenstein series.

## Contents

- `exists_direction_not_eventually_eq_zero`: a function holomorphic on an open set of a complex
  normed space and not identically zero near `ν₀` is not identically zero near `0` along some
  complex line `t ↦ ν₀ + t e`.
- `eventually_envelopingDerivative_eq_of_frechet` (local step) and
  `envelopingDerivative_eq_of_frechet` (global form): for a family `Φ ν` of functions on a finite
  central covering `E` of `GL_r(𝔸_K)`, meromorphic with domain of holomorphy `U` and locally
  given by Fréchet-valued meromorphic functions (`IsKPFrechetMeromorphic`), an element `a` of the
  archimedean enveloping algebra and an entire `χ`: if `a · Φ ν = χ(ν) Φ ν` for `ν ∈ U` in some
  nonempty open set, then for all `ν ∈ U`. These assume `CoverUniformGrowthTaylorStatement`, and
  `a` need not be central.
- `kpEisensteinCenterCharacter_of_inputs`: the Kazhdan–Patterson case, with `V` the shifted
  chamber `{ν | λ + Re ν − ρ in the open dominant chamber}`, that is
  `{ν | (λᵢ + Re νᵢ) − (λᵢ₊₁ + Re νᵢ₊₁) > 1 for consecutive i}` (`IsKPEisensteinDominant`;
  open and nonempty by `isOpen_setOf_isKPEisensteinDominant`,
  `nonempty_setOf_isKPEisensteinDominant`), where `Eis ν f = E(f_ν)` and the identity is
  `exists_differentiable_kpEisensteinSeries_centerInclusion`.

## Proof as implemented

*Global form.* Let `Ω` be the set of points `ν₀` such that `a · Φ ν = χ(ν) Φ ν` for all `ν ∈ U`
near `ν₀`. It is open by definition and contains the nonempty open set `V`. It is closed: at a
point `ν₁` of its closure, the Fréchet representative near `ν₁` and the local step show
`ν₁ ∈ Ω`. Since `ℂʳ` is connected, `Ω = ℂʳ` (`IsClopen.eq_univ`), and every `ν ∈ U` satisfies
the identity.

*Local step.* Let `F'` be the Fréchet-valued meromorphic representative on `B ∋ ν₁`.

1. *Numerator.* `exists_holomorphicNumerator_of_isMeromorphicOn` (module
   `KPEisensteinLocalRegularizationReduction`) gives a connected open `W ∋ ν₁`, a holomorphic `q`
   on `W`, not identically zero near `ν₁`, and a weakly holomorphic `k : ℂʳ → 𝔉` with
   `q • F' = k` on the regular points. Let `S` be the open dense holomorphy set of `F'` in `B`,
   and read `G ν = k ν` as a function on `E`. From the numerator equation and the agreement of
   `F'` with `Φ` on `S`, `q(ν) Φ ν(g) = G ν(g)` first holds on `(W ∩ U) ∩ S` (with `S` viewed in `ℂʳ` through the
   inclusion of `B`), a dense subset of
   the open set `W ∩ U` (which lies in `B`). Both sides are continuous in `ν` on `W ∩ U`, so the
   equality extends to all of `W ∩ U`.
2. *The identity for the numerator on all of `W`.* For each `g`, the function
   `h_g(ν) = ⟨a · k ν⟩(g) - χ(ν) G ν g` is holomorphic on `W`, because
   `x ↦ (a · x)(g)` is a continuous linear form on `𝔉` (`envelopingDerivativeCLM_apply`). At a
   point `ν ∈ W ∩ U` where `a · Φ ν = χ(ν) Φ ν`, `h_g(ν) = 0`: if `q(ν) = 0` then `G ν = 0`;
   otherwise `Φ ν = q(ν)⁻¹ G ν` is archimedean-smooth and `a` commutes with the scalar
   (`envelopingDerivative_smul`). The closure hypothesis gives a point `ν₂ ∈ W` near which the
   identity holds on `U`, so `h_g` vanishes on `U` near `ν₂`, hence near `ν₂` by density of `U`,
   hence on all of the connected `W` by the identity theorem
   (`eqOn_zero_of_isPreconnected_of_eventuallyEq_zero`).
3. *Recovering `Φ ν` at `ν ∈ W ∩ U`.* By the identity theorem `q` is not identically zero near
   `ν`, so `exists_direction_not_eventually_eq_zero` gives a direction `e` along which
   `t ↦ q(ν + t e)` has a finite order `m` at `0`, with lower derivatives zero and `m`-th
   derivative `c ≠ 0` (`LineJet.iteratedDeriv_eq_zero_of_lt_and_ne_zero`).
   `CoverUniformGrowthTaylorStatement` (through `exists_lineTaylorCoefficient`) gives `x ∈ 𝔉`
   whose image under every continuous linear form `φ` is the `m`-th derivative of
   `t ↦ φ(k(ν + t e))` at `0`. Evaluating at `g`, and using `G = q Φ` on the line near `0` and
   the Leibniz rule (`LineJet.iteratedDeriv_mul_eq_of_forall_lt`), gives `x = c • Φ ν`; so
   `Φ ν = c⁻¹ x` is archimedean-smooth.
4. *The identity at `ν`.* Applying the same to the linear form `x ↦ (a · x)(g)` and using step 2,
   `(a · x)(g)` is the `m`-th derivative at `0` of `t ↦ q(ν + t e) χ(ν + t e) Φ(ν + t e)(g)`,
   which by the Leibniz rule is `c χ(ν) Φ ν g`. Hence
   `a · Φ ν = c⁻¹ (a · x) = χ(ν) Φ ν`.
