# Finite level of the Kazhdan–Patterson intertwining integrals

Module `Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel`. The general results are in
the namespace `Langlands.Covering.GenuineAutomorphic`, the results on the Kazhdan–Patterson cover
in `Langlands.KazhdanPatterson`.

A function `φ` on a cover `p : E →* GL_r(𝔸_K)` has finite level (`HasFiniteLevel p φ`) if it is
right invariant under every element of some neighbourhood of the identity whose image has trivial
archimedean component. The module shows that finite level is preserved by passing to flat families
and to Borel intertwining integrals. On the Kazhdan–Patterson cover it follows that, for a section
`f ∈ 𝓕₀(ω)` and the flat family `F` through `f`, the height-normalized intertwining integral

`Mν(g) = I_w (F ν) g / ∏ᵢ ‖tᵢ‖^{(wν)ᵢ}` (`kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν`)

has finite level for every `ν ∈ ℂʳ`. With the transformation law and rational torus invariance of
`KPIntertwiningInducedLaw.lean`, the only property of `𝓕₀(ʷω)` left to check for `Mν` is
archimedean smoothness: continuity follows from smoothness and finite level. No integrability is
assumed. Where the intertwining integrand is not integrable the Bochner integral is `0`, and the
statements still hold.

## Setting

General part: `E` is a topological group and `p : E →* GL_r(𝔸_K)` a homomorphism. For the
intertwining integral, `s : GL_r(K) →* E`, `U : UnipotentLiftFamily p s`, a permutation `w` and a
measure `μ` on `𝔸_K` with the Borel σ-algebra. No other hypothesis on `μ` is needed.

Kazhdan–Patterson part: the variables of the section `General` of `KPEisensteinSeries.lean`
(cocycle data `D` for the tame level, the parameter `c`, the topologies of the local covers,
`hOpen`, `hπ`, `hA`, the rational lift `σ` with `hσ`), the lift family
`kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ` and a measure `μ` on `𝔸_K`. The topology on
the cover is `D.adelicTopology`. The last result also assumes that `μ` is a Haar measure of
covolume one (`IsCovolumeOneAdeleHaar μ`) and that `ω₁` is the conjugate of `ω` by `σ(P_w)`
(`IsConjugateCharacter (σ (permGL K w)) ω ω₁`), as in `KPEisensteinContinuationProperties`.

## Definition

- `finiteLevelFunctions p : Submodule ℂ (E → ℂ)`: the functions `φ` with `HasFiniteLevel p φ`.
  `mem_finiteLevelFunctions` states that membership is `HasFiniteLevel p φ`.

## Results

General results (namespace `Langlands.Covering.GenuineAutomorphic`):

- `eventually_mem_standardCompact (hp : Continuous p)`: for `y` near `1` in `E`, if the archimedean
  component of `p y` is `1` then `p y` lies in the standard compact subgroup
  `standardCompact K r = K_∞ × GL_r(Ô)`, with `K_∞` the standard maximal compact subgroup of the
  archimedean group.
- `HasFiniteLevel.flatBorelFamily hp hG ν`: if `p` is continuous and `G` has finite level, then
  every member `flatBorelFamily p G ν` of the flat family through `G` has finite level.
- `IsFlatBorelFamily.hasFiniteLevel hp hF hf ν`: the same for a family `F` with
  `IsFlatBorelFamily p f F`, for `f` of finite level.
- `HasFiniteLevel.borelIntertwiningIntegral U μ w hG`: if `G` has finite level, so has
  `borelIntertwiningIntegral U μ w G`. Continuity of `p` is not needed here.

Kazhdan–Patterson results (namespace `Langlands.KazhdanPatterson`):

- `kpNormalizedIntertwining_hasFiniteLevel`: if `f` has finite level on the cover and `F` is the flat
  family through `f`, then `kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F ν) ν` has finite
  level, for every permutation `w` and every `ν`.
- `kpNormalizedIntertwining_mem_kpEisensteinSections_of_isArchimedeanSmooth`: if moreover
  `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω` (that is, `f ∈ 𝓕₀(ω)`), `μ` is a Haar measure
  of covolume one, `ω₁` is the conjugate of `ω` by `σ(P_w)`, and `Mν` is smooth in the archimedean
  directions (`IsArchimedeanSmooth`), then `Mν ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω₁`.

## Proofs

**The subspace.** If `φ` and `ψ` are invariant on neighbourhoods of `1`, both are invariant on the
intersection, and so are `φ + ψ` and `a • φ`. The zero function is invariant under every element.

**Near the identity.** `GL_r(Ô) = FiniteAdelicGL.standardIntegral K r` is an open subgroup of
`GL_r(𝔸_K,fin)`. Its preimage under the continuous map `y ↦ (p y)_fin` is an open neighbourhood of
`1`. If moreover `(p y)_∞ = 1`, then `p y` lies in `standardCompact K r`
(`mem_standardCompact_iff`), because `1` lies in the archimedean factor `K_∞`.

**Flat families.** Let `G` be invariant under right translation by `y`, where `y` is near `1` and
`(p y)_∞ = 1`. By the previous step `p y ∈ standardCompact K r`. An Iwasawa diagonal of `p x` is
also one of `p (x h)` when `p h ∈ standardCompact K r`, so right translation by such an `h` commutes
with forming the flat family (`flatBorelFamily_comp_right_of_mem_standardCompact` of
`GenuineBorelCompactIntertwining.lean`). Hence `flatBorelFamily p G ν (e y)` equals
`flatBorelFamily p (G(· y)) ν e = flatBorelFamily p G ν e`. For `IsFlatBorelFamily p f F`,
`F ν = flatBorelFamily p f ν` (`IsFlatBorelFamily.eq_flatBorelFamily`).

**Intertwining integrals.** Right translation passes through the integrand, `I_w (G(· h)) g =
I_w G (g h)` (`borelIntertwiningIntegral_comp_right`). So if `G(· y) = G`, then
`I_w G (e y) = I_w G e`.

**Kazhdan–Patterson cover.** `kpNumberFieldAdelicProjection D` is continuous
(`kpNumberFieldAdelicProjection_continuous`). `kpNormalizedIntertwining w (F ν) ν` is by definition
the flat family through `I_w (F ν)` at `-wν`. Its finite level follows from the three general
results: first `F ν`, then `I_w (F ν)`, then the flat family through it. For the membership, the
finite level of `f` is part of `f ∈ 𝓕₀(ω)`. Continuity of `Mν` follows from archimedean smoothness
and finite level, because the projection is a local homeomorphism
(`kpNumberFieldAdelicProjection_isLocalHomeomorph`) and the cover is a topological group
(`RestrictedProductCocycleData.adelic_isTopologicalGroup`). This is
`continuous_of_archimedeanSmooth_of_hasFiniteLevel` of `GenuineEnvelopingDerivatives.lean`. Then
`kpNormalizedIntertwining_mem_kpEisensteinSections` of `KPIntertwiningInducedLaw.lean` gives the
membership.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, state in
Proposition II.1.2 (printed p. 110) that `I_w` maps `𝓕₀(ω)` to `𝓕₀(ʷω)`. For the flat sections
`f_ν` through `f ∈ 𝓕₀(ω)`, `KPIntertwiningInducedLaw.lean` proves the transformation law and the
rational torus invariance of `I_w f_ν` divided by the height character of `wν`. This module adds
finite level and reduces continuity to archimedean smoothness, which it takes as a hypothesis.
Finite level, that is invariance under an open compact subgroup of the finite adelic group, is
part of the definition of the space of smooth functions in the source. Its preservation by `I_w` is
the standard fact that the intertwining integral commutes with right translation.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
