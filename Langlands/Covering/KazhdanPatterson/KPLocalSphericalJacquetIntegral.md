# The local Jacquet integral at one place of the Kazhdan–Patterson cover

The module `Langlands.Covering.KazhdanPatterson.KPLocalSphericalJacquetIntegral` defines the local
factor at one place `v` of the adelic Jacquet integral `kpPlaceSetWhittakerIntegral` (module
`KPThetaWhittakerStatement`), and the normalization `μ_v(𝒪_v) = 1` of the Haar measure on the
completion `K_v`. With the normalized spherical vector it gives the pairing
`⟨λ_{η_v}, v_{0,v}⟩` of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§II.2, p. 119; *Corrections to: Metaplectic forms*, Publ. Math. IHÉS 62 (1985), p. 419).

## Definitions

- `strictUpper_weylInversionMatrix`: the matrix `weylInversionMatrix w Y`, with the entries `Y` at
  the positions `permutationInversions r w⁻¹` and zero elsewhere, is strictly upper triangular,
  since those positions `(i, j)` have `i < j`.
- `weylInversionUnipotent w Y : upperUnipotent r R`: the upper unitriangular matrix
  `1 + weylInversionMatrix w Y` (`upperUnipotentOfStrict`); `weylInversionUnipotent_val` records
  its matrix.
- `kpLocalJacquetIntegral D hA v μv ψv φ u`: for a place `v`, a measure `μv` on `K_v` (for the
  Borel σ-algebra), an additive character `ψv : AddChar K_v Circle`, a function `φ` on the local
  cover `G̃_v = (D.localCocycle v).Extension` and `u ∈ G̃_v`, the Bochner integral

  `∫ φ(u · (sectionMap (P_{w₀}))⁻¹ · ñ_v(Y)) · ψv(-∑ᵢ Y_{i,i+1}) d(μv^{⊗N})(Y)`

  over `Y : permutationInversions r w₀⁻¹ → K_v`, `w₀ = Fin.revPerm` the longest permutation, so
  that `Y` runs over the entries above the diagonal of `N(K_v)`. Here
  `ñ_v(Y) = kpLocalUpperUnipotentLift D hA v (weylInversionUnipotent w₀ Y)` is the canonical lift of
  the unipotent matrix `1 + Y`, `P_{w₀} = GroupScheme.GeneralLinear.permGL (K_v) w₀` is the
  permutation matrix, `sectionMap (P_{w₀})` is the element with coordinates `(1, P_{w₀})` in the
  cocycle coordinates, `∑ᵢ Y_{i,i+1}` is `simpleRootEntrySum (weylInversionMatrix w₀ Y)`, and the
  measure is `Measure.pi` of copies of `μv`. The value is `0` where the integrand is not
  integrable (Bochner's convention).
- `IsKPPlaceHaar v μv`: `μv` is an additive Haar measure on `K_v` and the ring
  `𝒪_v = kpNumberFieldIntegralRings v` has measure `1`. At an infinite place
  `kpNumberFieldIntegralRings v` is the whole completion, so no measure satisfies this.

## Results

- `isCompact_kpNumberFieldIntegralRings_inl`: at a finite place `v` the ring `𝒪_v` is compact. It
  is the image of the compact ring of integers of `v.adicCompletion K`
  (`Langlands.Global.isCompact_adicCompletionIntegers`) under the continuous equivalence
  `finitePlaceCompletionContinuousMulEquiv`; the identification of the two rings uses
  `finitePlaceCompletionRingEquiv_mem_integers_iff`,
  `finitePlaceCompletion_mem_integers_iff_norm_le_one` and `mem_kpNumberFieldIntegralRings_iff_norm`.
- `exists_isKPPlaceHaar`: at a finite place there is a measure `μv` with `IsKPPlaceHaar v μv`,
  namely `Measure.addHaarMeasure` of `𝒪_v` as a compact set with nonempty interior (open by
  `isOpen_kpNumberFieldIntegralRings`), which gives `𝒪_v` measure one
  (`Measure.addHaarMeasure_self`).

## Relation to the sources

In Kazhdan and Patterson (*Metaplectic forms*, §I.3, p. 74) the Whittaker functional at
`η_v ∈ H̃_v` on the principal series is the integral over `N(K_v)` of `φ(η_v w₀⁻¹ n) ψ̄(n)`, with
the inverse of the longest Weyl element and the conjugate additive character, for the Haar measure
of `N(K_v)` giving `N(𝒪_v)` volume one; `v_{0,v}` is the normalized spherical vector. The
definition implements this integral as the global integral `kpPlaceSetWhittakerIntegral` does:
`w₀⁻¹` is represented by `s(P_{w₀})⁻¹`, the inverse of the canonical lift of the permutation matrix,
and the conjugate character `ψ̄(n)` is the twist `ψ(-∑ᵢ Y_{i,i+1})`; the product measure of copies of `μv` with `μv(𝒪_v) = 1` gives `N(𝒪_v)` volume
one in the coordinates `Y`. At a tame place the cocycle is trivial on the integral level, so
`sectionMap (P_{w₀})` lies in the lifted level and `sectionMap (P_{w₀})⁻¹ = sectionMap (P_{w₀}⁻¹)`,
with `P_{w₀}⁻¹ = P_{w₀}` since `w₀` is an involution.
