# The holomorphy of the Jacquet integrals over `G̃_𝔸(S)` of the flat families

The module `Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyStatement` states that
the Jacquet integrals over `G̃_𝔸(S)` of the flat families of sections are holomorphic in the
parameter. The setting is the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of
Kazhdan and Patterson, as in `KPThetaWhittakerStatement`. The holomorphy holds on the set of
parameters where the real exponent of the section is strictly decreasing. That set is the range of
absolute convergence of the local Jacquet integrals. It contains the exceptional points, and it
contains the range of absolute convergence of the Eisenstein series. This file states the
holomorphy and does not prove it.

## Sources

- Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984). §I.3, p. 74 (PDF p. 41):
  the Jacquet integrals `λ_η` of the principal series `V(ω')` over a non-archimedean field, which
  converge when `ω` is dominant. §I.2, p. 71: exceptional quasicharacters are dominant.
- §I.6, Proposition I.6.1, p. 102 (PDF p. 69), gives the archimedean convergence chamber for
  the intertwining integral. The archimedean Jacquet integral is on p. 104 (PDF p. 71).
- §II.1, pp. 108–109 (PDF pp. 75–76), defines the analytic family `s ↦ ω_s ω`, where `ω_s` is the
  norm twist character, and the space `𝓕_*(ω_*)` of sections.
- §II.2, p. 120 (PDF p. 87), expresses `Ψ*(ω, f_*)` as a sum over rational torus cosets whose
  summands, for a pure tensor, are products of local Jacquet integrals. The finite-`S` expansion
  for the residue is on p. 119 (PDF p. 86). The holomorphy asserted here concerns the derived
  place-set integral `Λ_S(η, f_ν)` at a fixed `η`.

## Notation

The notation is that of `KPThetaWhittakerFiniteExpansion.md`:

- `G̃_𝔸(S) = kpPlaceSetCover D S`;
- `H̃_𝔸(S) = kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S`;
- `Λ_S(η, f) = kpPlaceSetWhittakerIntegral … μ ψ G̃_𝔸(S) f η`, the Bochner integral of
  `f(η σ(w₀)^{-1} ñ(Y)) ψ̄(∑ᵢ Y_{i,i+1})` over the coordinates `Y` of `N(𝔸_K)` whose lift `ñ(Y)` lies
  in `G̃_𝔸(S)`, for the product of copies of `μ`;
- `𝓕_*(ω') = borelInducedFunctions …` for `ω'`, the smooth functions `f` with
  `f(m g) = ω'(m) δ_B^{1/2}(m) f(g)` for `m ∈ H̃_{*,𝔸}` that are left invariant under the lift of
  `N(𝔸_K)`;
- `f_ν = flatBorelFamily (kpNumberFieldAdelicProjection D) f ν`, the flat family through `f`:
  `f_ν(g) = exp ⟨ν, H(g)⟩ f(g)` for the Iwasawa height `H` (`IsFlatBorelFamily`). In particular
  `f_0 = f`.

If `ω` has real exponent `λ` (`IsKPEisensteinExponent`, `|ω(m)| = ∏ᵢ ‖tᵢ‖^{λᵢ}` over the diagonal
idele `t`), then `|ω'|` is given by the same formula on `H̃_{*,𝔸}`. The reason is that `ω'` extends
`ω` and the `n`-th power of every element of `H̃_{*,𝔸}` lies in `H̃_{n,𝔸} Z̃_𝔸`. The real exponent of
`f_ν` is therefore `λ + Re ν`.

## The statement: `KPPlaceSetWhittakerHolomorphyProperties`

The data are a cover given by `D`, a lift `σ` of the rational points, a character `ε` of the
coefficients, a measure `μ` on `𝔸_K`, and:

- a quasicharacter `ω` with `IsKPEisensteinCharacter` and real exponent `λ`
  (`IsKPEisensteinExponent`);
- a family `H` with `IsKPLocalMaximalAbelianFamily`;
- a quasicharacter `ω'` of `H̃_{*,𝔸} = kpAdelicLocalProduct D H` with `IsKPStarCharacter`;
- a nontrivial continuous character `ψ` of `𝔸_K` trivial on `K`.

The property asserts a finite set `S₀` of places with the following property. For every finite
`S ⊇ S₀`, every `f ∈ 𝓕_*(ω')` and every `η ∈ H̃_𝔸(S)`, the function `ν ↦ Λ_S(η, f_ν)` is complex
differentiable (`DifferentiableOn ℂ`) on

  `Ω_λ = {ν ∈ ℂʳ : λⱼ + Re νⱼ < λᵢ + Re νᵢ whenever j = i + 1}`,

the set of parameters for which `λ + Re ν` is strictly decreasing.

`Ω_λ` is open and convex. It contains the range of absolute convergence of the Eisenstein series,
`IsKPEisensteinDominant (λ + Re ν)` (the consecutive gaps exceed `1`). At an exceptional `ω`
(`IsKPAdelicExceptionalCharacter`) the consecutive gaps of `λ` are `1/n`
(`IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq_one`), so `0 ∈ Ω_λ`. The statement does not
ask `f` to be a pure tensor or to be spherical outside `S`.

## Why the statement holds

Let `S₀` contain the places outside `kpNumberFieldTamePlaces n`, so
that for `v ∉ S` the coordinates of `ñ(Y)` at `v` range over `𝒪_v`. The domain of integration is
then `∏_{v ∈ S} N(K_v) × ∏_{v ∉ S} N(𝒪_v)` in coordinates. The restriction of `μ` to
`∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v` is a positive multiple of a product of local Haar measures when `μ`
is a Haar measure, as in the number field form. For
`v ∉ S` the components of `η` lie in `H̃_v ∩ K_v^*`, and those of `σ(w₀)^{-1} ñ(Y)` in `GL_r(𝒪_v)`.
So the Iwasawa height of `η σ(w₀)^{-1} ñ(Y)` only depends on the components at `S`. Write
`B̃_S = H̃_S N_S`. `H̃_{*,S}` has finite index in `H̃_S` for the finite set `S`, and `f` is continuous
on the compact preimage of the maximal compact subgroup. Together with the left law of `f`, this
gives the bound

  `|f_ν(η σ(w₀)^{-1} ñ(Y))| ≤ C ∏_{v ∈ S} ‖a_v(η_v w₀^{-1} ñ_v(Y_v))‖^{λ + Re ν + ρ}`,

where `a_v` is the diagonal part of the local Iwasawa decomposition. The local integrals of the
right side over `N(K_v)` are the positive intertwining integrals for the longest element. They
converge when `λ + Re ν` is strictly decreasing, by §I.2, Proposition I.2.3 and §I.3, p. 74 at
the finite places, and by §I.6, Proposition I.6.1 and p. 104 at the archimedean places.
Around any parameter in this chamber, take a small closed box of real parts lying entirely
in the chamber. For each fixed integration point the logarithm of the height weight is affine
in the real parts. The weight is therefore bounded on the box by the sum of its values at the
real corners, which is an integrable majorant. The integrand `exp ⟨ν, H(g)⟩ f(g)` is entire in
`ν` for fixed `g` (`IsFlatBorelFamily.differentiable`). Holomorphy follows by holomorphic
integration with this locally uniform majorant.

## The number field form: `KPPlaceSetWhittakerHolomorphyStatement`

`KPPlaceSetWhittakerHolomorphyStatement` asserts `KPPlaceSetWhittakerHolomorphyProperties` for the
cover `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` with its rational lift
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. It is asserted for every injective character
`ε` of `μ_n(K)` and every measure `μ` with `IsCovolumeOneAdeleHaar μ`. The binders are those of
`KPThetaWhittakerExpansionStatement` in
`Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion`.

## Related statements

- `KPThetaWhittakerFiniteExpansion`: the coefficient functions `c_S`, whose expansion involves the
  values `Λ_S(η, f)` at `ν = 0`.
- `KPWhittakerIntegralStatement` (proved by `kpWhittakerIntegral` in
  `KPWhittakerIntegralProof`): the convergence of the local Jacquet integrals over a
  non-archimedean field for dominant data.
- `KPEisensteinWhittakerUnfolding` in `KPEisensteinWhittakerStatement` (proved by
  `kpEisensteinWhittakerUnfolding`): the unfolding of
  the Whittaker coefficient of the Eisenstein series into `kpPlaceSetWhittakerIntegral` over
  `Set.univ`, the Jacquet integral over all of `N(𝔸_K)`, in the range of absolute convergence.
