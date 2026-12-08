# The splitting of the Jacquet integral at an added place

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingStatement` states
that, for a function spherical outside `S`, the Jacquet integral at `S ∪ {v}` is the Jacquet
integral at `S` times the local Jacquet integral at `v` of the spherical vector. This is the
splitting `Λ_{S ∪ {v}}(η ι_v(u), f) = Λ_S(η, f) ⟨λ_u, v_{0,v}⟩` used by Kazhdan and Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 119, in the passage from `c_{S ∪ {v}}`
to `c_S`. The file states the property and does not prove it. The module
`KPThetaWhittakerPlaceFibreReduction` proves that this statement and
`KPThetaWhittakerPlaceCorrectionStatement` imply `KPThetaWhittakerPlaceFibreStatement`.

## Sources and provenance

Kazhdan and Patterson use the factorization of the Jacquet integral of a pure tensor into local
integrals without stating it separately (§II.2, p. 119, where the global Whittaker functional of
`f` is written through the local pairings `⟨λ_{η_v}, v_{0,v}⟩`). The Lean statement is derived:
it is this factorization at one place, for the integrals `kpPlaceSetWhittakerIntegral` of the
Library and the local integral `kpLocalJacquetIntegral` of the module
`KPLocalSphericalJacquetIntegral`.

## Notation

The notation is that of `KPThetaWhittakerPlaceFibreStatement.md`: `H̃_𝔸(S) =
kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S`, `ι_v = D.localEmbedding v`, `Λ_T(y, f) =
kpPlaceSetWhittakerIntegral U μ ψ (kpPlaceSetCover D T) f y` with
`U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`, and `IsKPSphericalPureTensorOutside D S f`.
In addition

- `J_v(u) = kpLocalJacquetIntegral D hA v μv (ψ.compAddMonoidHom (kpAdeleSingle v)) φ_v u`, the local
  Jacquet integral for the character `ψ_v = ψ ∘ kpAdeleSingle v` of `K_v` and the measure `μv`;
- `φ_v = kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v)`, the
  normalized spherical vector of the local character of `ω'` (module `KPLocalSphericalVectors`);
- `IsKPPlaceHaar v μv`: `μv` is a Haar measure on `K_v` with `μv(𝒪_v) = 1`.

## `KPThetaWhittakerPlaceSplittingProperties`

Data: a quasicharacter `ω` of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`,
a family `H` with `IsKPLocalMaximalAbelianFamily D H`, inclusions `hc`, `hB`, a quasicharacter `ω'`
of `kpAdelicLocalProduct D H` with `IsKPStarCharacter`, and a continuous character `ψ` of `𝔸_K`
trivial on `K` and nontrivial. The property asserts a finite set `S₀` of places such that for every
finite `S ⊇ S₀`, every place `v ∉ S`, every `μv` with `IsKPPlaceHaar v μv`, every `f` in
`borelInducedFunctions … ω'` with `IsKPSphericalPureTensorOutside D S f`, every `η ∈ H̃_𝔸(S)` and
every `u` in the local cover at `v`,

`Λ_{S ∪ {v}}(η ι_v(u), f) = Λ_S(η, f) · J_v(u)`.

The set `S ∪ {v}` is `insert v S`, formed with classical decidable equality of places as in
`KPThetaWhittakerPlaceFibreStatement`. The residue, the exponent and the Eisenstein series of
`KPThetaWhittakerPlaceFibreProperties` are not among the data: the splitting concerns only `f`.

`KPThetaWhittakerPlaceSplittingStatement` asserts the property on the number field cover of
`KPThetaWhittakerStatement`, with the data and quantifiers of `KPThetaWhittakerPlaceFibreStatement`
(an injective `ε` and a covolume-one Haar measure `μ` on `𝔸_K`, `IsCovolumeOneAdeleHaar μ`).

## Why the property is expected to hold

The expectation concerns `KPThetaWhittakerPlaceSplittingStatement` only. The general property
`KPThetaWhittakerPlaceSplittingProperties` quantifies over every central character `ε` and every
measure `μ` on `𝔸_K`, and the argument below does not apply to it: step 2 identifies the local
factor of `f` at `v` with the spherical vector, which uses the injectivity of `ε` and the
centralizer condition of the Hilbert-symbol cover, and step 3 uses that `μ` is a Haar measure.
On the number field cover of `KPThetaWhittakerStatement`, with `ε` injective and
`IsCovolumeOneAdeleHaar μ`:

1. Choice of `S₀`: the places outside `kpNumberFieldTamePlaces n` (in particular the infinite
   places), the places where `ψ_v` is nontrivial on `𝒪_v`, those where the local character of `ω'`
   is nontrivial on the lifted integral torus, and those excluded by the last clause of
   `IsKPLocalMaximalAbelianFamily`. All are finite sets.
2. Factorization of the integrand: write the adelic coordinates as `Y = (Y^v, Y_v)` with
   `Y^v` the components away from `v`. The lift `ñ(Y)` is `ñ(Y^v) ι_v(ñ_v(Y_v))`, the global
   lift of the matrices supported at `v` being `ι_v` of the canonical local lift
   (`localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent`), and elements of the adelic cover
   supported at disjoint places commute. For `f(x) = ∏_w F_w(x_w)`, the integrand at `η ι_v(u)` is
   a constant (from the central parts of `η` and `σ(P_{w₀})`) times a function of `Y^v`
   independent of `u`, times `F_v(η_v u w̃₀⁻¹ ñ_v(Y_v)) ψ_v(-∑ᵢ (Y_v)_{i,i+1})`. For `f ≠ 0`,
   `F_v = φ_v` by `kpNumberField_eq_kpLocalSphericalVector_of_pureTensor`
   (`KPMaximalAbelianSphericalFactors`). It applies `eq_kpLocalSphericalVector_of_pureTensor`
   (`KPPureTensorSphericalFactors`), whose hypotheses are the injectivity of `ε` (`f` is genuine
   for a faithful central character) and the condition that every element of `H̃_v` commuting with
   `K̃_v ∩ H̃_v` lies in `H v (K̃_v ∩ H̃_v)`; on the Hilbert-symbol cover the latter holds at every
   tame place for every family as in `IsKPLocalMaximalAbelianFamily`
   (`exists_mul_of_commute_of_isKPLocalMaximalAbelianFamily`). Moreover `φ_v(η_v g) = φ_v(g)` because
   `η_v` lies in the lifted integral torus, inside `H v`, where the local character is trivial.
3. Integration: the set `{Y | ñ(Y) ∈ G̃_𝔸(S)}` restricts `Y_v` to `𝒪_v`, where the factor at `v`
   is `1` (all elements in the lifted level, `ψ_v` trivial on `𝒪_v`), while
   `{Y | ñ(Y) ∈ G̃_𝔸(S ∪ {v})}` leaves `Y_v` free. A Haar measure on `𝔸_K` is the product of a Haar
   measure on the adeles away from `v` and `μv`; with `μv(𝒪_v) = 1` the integral of a product of
   functions of `Y^v` and `Y_v` is the product of the integrals. This holds for Bochner's integral
   also when an integral diverges, both sides being then `0`. For `f = 0` both sides vanish.

This file does not prove these steps.
