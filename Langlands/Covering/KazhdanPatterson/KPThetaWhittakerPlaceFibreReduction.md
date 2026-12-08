# The fibre identity from the splitting and the Corrections identity

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceFibreReduction` proves that
the splitting `KPThetaWhittakerPlaceSplittingStatement` of the Jacquet integral at an added place
and the Corrections identity `KPThetaWhittakerPlaceCorrectionStatement` (Kazhdan and Patterson,
*Corrections to: Metaplectic forms*, Publ. Math. IHÉS 62 (1985), p. 419) imply the fibre identity
`KPThetaWhittakerPlaceFibreStatement`. It proves none of the three statements. The notation is that
of `KPThetaWhittakerPlaceFibreStatement.md` and `KPThetaWhittakerPlaceSplittingStatement.md`.

## Results

- `finsum_mul_eq_mul_of_forall_eq_mul`: for functions `c, Λ', J : ι → ℂ` and `L, T, c₀ ∈ ℂ`, if
  `Λ'(i) = L · J(i)` for every `i` and `∑ᶠ i, c(i) J(i) = T c₀`, then
  `∑ᶠ i, c(i) Λ'(i) = T c₀ L`. Proof: rewrite each summand as `L · (c(i) J(i))` and take `L` out
  of the sum with `mul_finsum`, which holds without finiteness of the support since `ℂ` has no zero
  divisors.
- `kpThetaWhittakerPlaceFibreProperties_of_splitting`: for every cover `D` and data as in
  `KPThetaWhittakerPlaceFibreProperties`,
  `KPThetaWhittakerPlaceSplittingProperties … → KPThetaWhittakerPlaceCorrectionProperties … →
  KPThetaWhittakerPlaceFibreProperties …`.
- `kpThetaWhittakerPlaceFibreStatement_of_splitting`:
  `KPThetaWhittakerPlaceSplittingStatement.{u} → KPThetaWhittakerPlaceCorrectionStatement.{u} →
  KPThetaWhittakerPlaceFibreStatement.{u}`, by applying the previous result to the number field
  cover of `KPThetaWhittakerStatement`.

## Proof of `kpThetaWhittakerPlaceFibreProperties_of_splitting`

Given the data of the fibre identity, apply the splitting to `ω, H, ω', ψ` and the Corrections
identity to all the data; they give finite sets `S₁` and `S₂`. Let `S₃` be the finite set of places
outside `kpNumberFieldTamePlaces n` (`eventually_kpNumberFieldTamePlaces`), and take
`S₀ = S₁ ∪ S₂ ∪ S₃`. For `S ⊇ S₀` and `v ∉ S`, the place `v` is tame, hence a finite place
`Sum.inl w` (`kpNumberFieldTamePlaces` contains no infinite place), and `exists_isKPPlaceHaar`
gives `μv` with `IsKPPlaceHaar v μv`. For a coefficient function `c'` at `S ∪ {v}`, a pure tensor
`f` spherical outside `S` and `η ∈ H̃_𝔸(S)`, the splitting gives
`Λ_{S ∪ {v}}(η ι_v(u), f) = Λ_S(η, f) J_v(u)` for every representative `u`, and the Corrections
identity gives `∑ᶠ_u c'(η ι_v(u)) J_v(u) = T_v c'(η)`. Then
`finsum_mul_eq_mul_of_forall_eq_mul` with `L = Λ_S(η, f)`, `T = T_v` and `c₀ = c'(η)` gives
`∑ᶠ_u c'(η ι_v(u)) Λ_{S ∪ {v}}(η ι_v(u), f) = T_v c'(η) Λ_S(η, f)`.
