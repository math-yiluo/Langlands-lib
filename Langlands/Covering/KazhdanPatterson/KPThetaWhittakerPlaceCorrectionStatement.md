# The Corrections identity at an added place

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceCorrectionStatement` states
the identity of Kazhdan and Patterson, *Corrections to: Metaplectic forms*, Publ. Math. IHÉS 62
(1985), p. 419,

`∑_{η_v ∈ H̃_{*,v} \ H̃_v} c_{S ∪ {v}}(η × η_v) ⟨λ_{η_v}, v_{0,v}⟩ = c_{S ∪ {v}}(η × 1) T_v`,

for the coefficient functions of the residue `θ`, with the local pairing `⟨λ_{η_v}, v_{0,v}⟩`
written as the local Jacquet integral `kpLocalJacquetIntegral` of the spherical vector. The file
states the property and does not prove it. The module `KPThetaWhittakerPlaceFibreReduction` proves
that this statement and `KPThetaWhittakerPlaceSplittingStatement` imply
`KPThetaWhittakerPlaceFibreStatement`.

## Sources

- Kazhdan–Patterson, *Corrections to: Metaplectic forms*, p. 419: the relation above, with
  `T_v = (1 − q_v⁻²) ⋯ (1 − q_v^{-r}) / (1 − q_v⁻¹)^{r−1}`, obtained from Theorem I.4.2 and
  Proposition I.2.4.
- Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 119: the
  coefficient functions `c_S`, the vectors `v_{0,v}` and the relations `(*)`; §I.4, pp. 85–90:
  Theorem I.4.2, the value of a Whittaker functional of the local exceptional representation on
  the spherical vector, for coefficients satisfying the relations `(*)`.

The Lean statement is the relation of p. 419 in the notation of the Library; see "Relation to the
source".

## Notation

The notation is that of `KPThetaWhittakerPlaceFibreStatement.md` and
`KPThetaWhittakerPlaceSplittingStatement.md`. In particular `J_v(u) = kpLocalJacquetIntegral D hA v
μv (ψ.compAddMonoidHom (kpAdeleSingle v)) φ_v u`, with
`φ_v = kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v)`,
`IsKPPlaceHaar v μv` means that `μv` is a Haar measure on `K_v` with `μv(𝒪_v) = 1`, and
`T_v = kpWhittakerCorrection r {v}`, which at a finite place is
`∏_{k=1}^{r-1} (1 + q_v⁻¹ + ⋯ + q_v^{-k})`, the factor of p. 419 since
`(1 − q_v^{-(k+1)}) / (1 − q_v⁻¹) = 1 + q_v⁻¹ + ⋯ + q_v^{-k}`.

## `KPThetaWhittakerPlaceCorrectionProperties`

The data and hypotheses are those of `KPThetaWhittakerPlaceFibreProperties` (an exceptional
quasicharacter `ω` with exponent `l`, root characters and their completed L-functions, the
continued Eisenstein series `Eis` with a residue `θ`, the family `H`, the character `ω'` of
`H̃_{*,𝔸}` and the character `ψ`). The property asserts a finite set `S₀` of places such that for
every finite `S ⊇ S₀`, every place `v ∉ S`, every coefficient function `c'` at `S ∪ {v}`
(`IsKPThetaWhittakerCoefficientAt … (insert v S) c'`), every `μv` with `IsKPPlaceHaar v μv` and
every `η ∈ H̃_𝔸(S)`,

`∑_{u ∈ H v \ H̃_v} c'(η ι_v(u)) J_v(u) = T_v c'(η)`.

The sum is the finite sum `∑ᶠ` over the right cosets of `H v` in `H̃_v = kpLocalTorusPreimage D v`,
each evaluated at its representative `Quotient.out`, as in `KPThetaWhittakerPlaceFibreStatement`.
The set `S ∪ {v}` is `insert v S`, formed with classical decidable equality of places.

`KPThetaWhittakerPlaceCorrectionStatement` asserts the property on the number field cover of
`KPThetaWhittakerStatement`, with the data and quantifiers of `KPThetaWhittakerPlaceFibreStatement`.

## Relation to the source

The elements `η ι_v(u)` are the elements `η × η_v` of the *Corrections*, the cosets `H v u` are the
cosets `H̃_{*,v} η_v`, and `J_v(u)` is the pairing `⟨λ_u, v_{0,v}⟩` of the Whittaker functional at
`u` with the normalized spherical vector, for the Haar measure of `N(K_v)` giving `N(𝒪_v)` volume
one (see `KPLocalSphericalJacquetIntegral.md`). For `S ⊇ S₀` the place `v` is a finite place where
`ψ` is unramified, so that `T_v` and the normalizations are those of Theorem I.4.2. The identity is
expected because the relations `(*)` at `v` hold for the coefficient functions of the theta
representation, which makes `u ↦ c'(η ι_v(u))` the coefficients of a Whittaker functional of the
local exceptional representation, and Theorem I.4.2 with Proposition I.2.4 evaluates such a
functional on `v_{0,v}`. For `S ⊇ S₀` the coefficient function at `S ∪ {v}` is determined by the
expansion (the separation of Lemma I.3.1, p. 74, stated globally in
`KPPlaceSetWhittakerSeparationStatement`). This file does not prove the relations `(*)`, the local
theorem or the uniqueness.
