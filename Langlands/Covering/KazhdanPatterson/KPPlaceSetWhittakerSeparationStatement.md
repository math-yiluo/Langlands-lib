# The separation of the cosets by the Jacquet integrals over `G̃_𝔸(S)`

The module `Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerSeparationStatement` states a
global form of Lemma I.3.1 of Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), at the places of a large finite set `S`. The setting is the number field cover of
`GL_r(𝔸_K)` built from their Hilbert symbol, as in `KPThetaWhittakerStatement`. For every
`η ∈ H̃_𝔸(S)` there is a pure tensor `f` spherical outside `S` whose Jacquet integral over `G̃_𝔸(S)`
is nonzero at `η`. The Jacquet integrals of its flat family vanish at every point of `H̃_𝔸(S)`
outside the coset `H̃_{*,𝔸}(S) η`. On p. 119 Kazhdan and Patterson use the lemma, tacitly at all
places of `S`, when they speak of the coefficient function `c_S` of the finite expansion: it is
what determines `c_S`. This file states the separation and does not prove it.

## Sources

- Kazhdan–Patterson, *Metaplectic forms*. §I.3, p. 74 (PDF p. 41): the Jacquet integrals `λ_η`
  and Lemma I.3.1. For every `η` there is `f` in the induced representation with
  `⟨λ_{η'}, f⟩ ≠ 0` exactly when `η'^{-1} η ∈ H̃_*`. Its proof, p. 75 (PDF p. 42), takes a function
  supported on `B̃_* η L w₀` for a small open compact subgroup `L`. The lemma is stated for a
  non-archimedean local field.
- §II.2, p. 118 (PDF p. 85), chooses `S` to include the archimedean places, the finite
  places with `|n|_v < 1`, and the places without a `K_v^*`-fixed vector. It also takes
  the extension to be canonical outside `S`. Page 119 (PDF p. 86) uses the vectors
  `v_{0,v}` with `v_{0,v}(1) = 1` in the space `V(S)` for the expansion with coefficients `c_S`.
- §I.1, p. 60 (PDF p. 27), describes the canonical extension and the normalized spherical vector
  in Lemma I.1.3 and the notation following it.
- §II.1, p. 109 (PDF p. 76): the spaces `𝓕₀(ω)` and `𝓕_*(ω_*)` and the relation
  `f₀(g) = ∑_{h ∈ H*_{n,k} Z*_k \ H*_k} f_*(hg)`.

## Notation

The notation is that of `KPThetaWhittakerFiniteExpansion.md`. In brief:

- `G̃_𝔸(S) = kpPlaceSetCover D S`;
- `H̃_𝔸(S) = kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S`;
- `H̃_{*,𝔸}(S) = kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S`;
- `Λ_S(η, f) = kpPlaceSetWhittakerIntegral … μ ψ G̃_𝔸(S) f η`, the Jacquet integral of `f` at `η`
  over the coordinates of `N(𝔸_K)` whose lift lies in `G̃_𝔸(S)`;
- `𝓕₀(ω) = kpEisensteinSections …` and `𝓕_*(ω') = borelInducedFunctions …` for `ω'`;
- `f_ν = flatBorelFamily (kpNumberFieldAdelicProjection D) f ν` is the flat family through `f`:
  `f_ν(g) = exp ⟨ν, H(g)⟩ f(g)` for the Iwasawa height `H`. In particular `f_0 = f`
  (`flatBorelFamily_zero`).

## Pure tensors spherical outside `S`: `IsKPSphericalPureTensorOutside`

`IsKPSphericalPureTensorOutside D S f` is the conjunction of the two conditions on the test
functions in condition 3 of `IsKPThetaWhittakerCoefficientAt`, word for word:

- (a) there are functions `F v` on the local covers with `F v = 1` on `D.liftedLevel v` for
  every `v ∉ S`, and `f(x) = ∏ᶠ_v F v (x_v)` for the image `x` in the adelic cover of every
  restricted family;
- (b) `f(g y) = f(g)` for every `g` and every `y` in `D.liftedLevelAway S`, the lift of
  `∏_{v ∉ S} K_v^*`.

`KPThetaWhittakerFiniteExpansion.md` explains why, for the large sets `S` below, the nonzero
functions with (a) and (b) are the nonzero pure tensors of the space `V(S)` of p. 119.

## The statement: `KPPlaceSetWhittakerSeparationProperties`

The data are a cover given by `D`, a lift `σ` of the rational points, a character `ε` of the
coefficients, a measure `μ` on `𝔸_K`, and:

- a quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸` with `IsKPEisensteinCharacter`;
- a family `H` of local maximal commutative subgroups with `IsKPLocalMaximalAbelianFamily`;
- a quasicharacter `ω'` of `H̃_{*,𝔸} = kpAdelicLocalProduct D H` with `IsKPStarCharacter`;
- a nontrivial continuous character `ψ` of `𝔸_K` trivial on `K`.

These are the hypotheses of `KPThetaWhittakerProperties` that concern the induced spaces, without
the Eisenstein series and the residue. The property asserts a finite set `S₀` of places with the
following property. For every finite `S ⊇ S₀` and every `η ∈ H̃_𝔸(S)` there are `f₀ ∈ 𝓕₀(ω)` and
`f ∈ 𝓕_*(ω')` such that:

1. `f₀(g) = ∑'_t f(σ(t) g)` for every `g`, where `t` runs over the rational diagonal matrices
   modulo `kpRationalPowerCenterTorus D c σ`, as in `IsKPThetaWhittakerCoefficientAt`;
2. `IsKPSphericalPureTensorOutside D S f`;
3. `Λ_S(η, f) ≠ 0`;
4. `Λ_S(η', f_ν) = 0` for every `ν ∈ ℂʳ` and every `η' ∈ H̃_𝔸(S)` with `η' ≠ h η` for all
   `h ∈ H̃_{*,𝔸}(S)`.

Items 3 and 4 at `ν = 0` say that, among the points of `H̃_𝔸(S)`, `Λ_S(·, f)` is nonzero at `η`
and vanishes off the right coset `H̃_{*,𝔸}(S) η`. Lemma I.3.1 is phrased with the left cosets
`η H̃_*`. The two agree, because the commutators of the torus preimage lie in the central
coefficients, which `H̃_{*,𝔸}` contains, so `H̃_{*,𝔸}` is normal in `H̃_𝔸`. On the other points of
`H̃_{*,𝔸}(S) η`, `Λ_S(h η, f) = (ω' δ_B^{1/2})(h) Λ_S(η, f)` follows from the left transformation
law of `f`.

Item 4 is asserted for the whole flat family because the multiplier `exp ⟨ν, H(g)⟩` does not
change the support of `f`. This is the form in which the separation enters an analytic
continuation in `ν`. The functions `f₀` and `f` may depend on `S` and `η`.

## Why the statement holds

Let `S₀` contain the following places:

- the places outside `kpNumberFieldTamePlaces n`, namely the archimedean places and the
  finite places with `|n|_v < 1`;
- the places where `ψ` is ramified;
- the places where the lifted level is not open, or where `H v` does not contain
  `D.liftedLevel v ⊓ kpLocalTorusPreimage D v`;
- the places where the component of `σ(w₀)` is not in the lifted level;
- the places where `ω'_v` is nontrivial on `H̃_{*,v} ∩ K_v^*`, since a `K_v^*`-fixed
  vector with value `1` at the identity cannot be chosen there. On that intersection the
  half modulus is `1`, and a fixed vector `f_v` satisfies `f_v(1) = f_v(k) = ω'_v(k) f_v(1)`.

This is a finite set, the last part because `ω'` is continuous. For `S ⊇ S₀` and
`η = (η_v) ∈ H̃_𝔸(S)`, take the pure tensor with the following local factors.

- At `v ∈ S`, the factor is supported on `B̃_{*,v} η_v w₀^{-1} N_v⁰` and equals
  `(ω'_v δ_v^{1/2})(b) φ_v(m)` at `b η_v w₀^{-1} m`, with `b ∈ B̃_{*,v}` and the inducing
  character extended trivially on the lifted unipotent radical. Here `N_v⁰` is a small
  neighbourhood of `1` in `N(K_v)` and `φ_v` is a bump function on it with nonzero
  `ψ̄_v`-integral. This is the construction in the proof of Lemma I.3.1 (p. 75) at a finite
  place. A smooth bump function gives the corresponding vector at an archimedean place.
- At `v ∉ S`, the factor is the `K_v^*`-invariant vector `v_{0,v}` with `v_{0,v}(1) = 1`.
  The triviality of `ω'_v` on `H̃_{*,v} ∩ K_v^*` gives the canonical extension at these tame
  places, so Lemma I.1.3 supplies this normalized vector.

Then `f₀` is the finite sum of p. 109. Only finitely many cosets of the rational torus meet the
support of `f(σ(·) g)`. The flat family keeps the support. By the uniqueness of the Bruhat
decomposition, `f_ν(η' σ(w₀)^{-1} ñ(Y))` vanishes unless `η'_v ∈ H̃_{*,v} η_v` at every `v ∈ S`.
At the places `v ∉ S`, `η'_v` and `η_v` lie in `H̃_v ∩ K_v^* ⊆ H̃_{*,v}`. This gives item 4. At
`η' = η` the integrand at a place `v ∉ S` is identically `1` on `N(𝒪_v)`, since `ψ_v` is trivial
on `𝒪_v` and `v_{0,v}` is `1` on the lifted level. The restriction of `μ` to
`∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v` is a positive multiple of a product of local Haar measures. So
`Λ_S(η, f)` is a nonzero multiple of the product of the local integrals of the `φ_v ψ̄_v`, which
gives item 3.

The measure enters only through item 3, and the number field form assumes
`IsCovolumeOneAdeleHaar μ`. For `r ≥ 2` and `μ = 0` every `Λ_S` vanishes and item 3 fails. For
`r ≤ 1` there are no unipotent coordinates: the product measure `Measure.pi` over the empty index
type is a Dirac measure, so `Λ_S(η, f)` is the value `f(η σ(w₀)^{-1})` for every `μ`.

## The number field form: `KPPlaceSetWhittakerSeparationStatement`

`KPPlaceSetWhittakerSeparationStatement` asserts `KPPlaceSetWhittakerSeparationProperties` for the
cover `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` with its rational lift
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. It is asserted for every injective character
`ε` of `μ_n(K)` and every measure `μ` with `IsCovolumeOneAdeleHaar μ`. The binders are those of
`KPThetaWhittakerExpansionStatement` in `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerFiniteExpansion`.

## Related statements

- `KPThetaWhittakerFiniteExpansion`: the coefficient functions `c_S` of
  `IsKPThetaWhittakerCoefficientAt`. With the separation, two coefficient functions at `S` that
  satisfy condition 3 for the same residue agree on `H̃_𝔸(S)`.
- `KPWhittakerIntegralStatement` and `KPWhittakerTestVector`: the local Jacquet integrals over a
  non-archimedean field, with the separation of Lemma I.3.1 and the test vectors supported on
  `B̃_* η L w₀`.
