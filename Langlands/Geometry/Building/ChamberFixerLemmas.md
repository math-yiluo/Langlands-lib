# Fixing facets, chambers and their vertices

Module `Langlands.Geometry.Building.ChamberFixerLemmas`.

This module collects general facts about the action of `N(F)` and of the parahoric subgroups
on the apartment `A(S)` of building data `P : ParahoricBuildingData G`, with one fact about
hyperplane arrangements and one about group actions. Nothing here is specific to `GL_N`.

## Facet closures (namespace `Langlands.Geometry.Building.AffineRootSystem`)

Here `A` is a real affine space, `Ψ` a set of affine functionals on `A`, and `facet`,
`facetClosure`, `IsFaceOf` are the notions of the module
`Langlands.Geometry.Building.AffineRootSystem`, defined by sign conditions.

- `sign_midpoint_eq`: if `b = 0` or `b` has the sign of `a`, then the midpoint of `a` and `b`
  has the sign of `a`.
- `midpoint_mem_facet`: if `v` lies in the closure of the facet of `x`, then the midpoint of
  `x` and `v` lies in the facet of `x`. For each `ψ ∈ Ψ`, `ψ` of the midpoint is the midpoint
  of `ψ x` and `ψ v` (`AffineMap.map_midpoint`), and `ψ v` is zero or has the sign of `ψ x`.
- `apply_eq_self_of_mem_facetClosure`: **an affine map `e : A →ᵃ[ℝ] A` that fixes the facet of
  `x` pointwise fixes its closure pointwise.** `e` fixes `x` and the midpoint `m` of `x` and
  `v`, and `v` is the reflection of `x` through `m` (`midpoint_eq_iff`). So `e v` is the
  reflection of `e x = x` through `e m = m`, which is `v`.
- `apply_eq_self_of_isFaceOf`: an affine map fixing a facet `C` pointwise fixes every vertex
  of `C`, that is, every `v` such that `{v}` is a face of `C`. By the definition of
  `IsFaceOf`, `C` is the facet of some `x` and `v` lies in the closure of that facet.

## Cycles of an element and of its inverse (namespace `Langlands.Geometry.Building`)

Let a group `M` act on `α`, with `t ∈ M`, `x₀ ∈ α` and `t^N x₀ = x₀`.

- `inv_pow_smul_eq_pow_neg_smul`: for `k : Fin N`, `t^{-k} x₀ = t^{(-k : Fin N)} x₀`, where
  `(-k : Fin N)` has value `(N - k) mod N`.
- `injective_inv_pow_smul`: if `k ↦ t^k x₀` is injective on `Fin N`, so is `k ↦ t^{-k} x₀`.
- `range_inv_pow_smul`: `k ↦ t^{-k} x₀` and `k ↦ t^k x₀` have the same range on `Fin N`.
- `inv_pow_smul_eq_self`: `t^{-N} x₀ = x₀`.

So if `t` permutes `x₀, …, t^{N-1} x₀` as a cycle of length `N`, then `t⁻¹` permutes the
same points as a cycle of length `N`.

## Building data (namespace `Langlands.Geometry.Building.ParahoricBuildingData`)

- `smul_eq_self_of_mem_normalizerZero`: **`Z(F)^0 ⊆ N(F)` (`P.normalizerZero`) acts trivially
  on the apartment.** `Z(F)^0 ⊆ Z(F)^1`
  (`ZeroSubgroupDatum.centralizerZero_le_rationalCommonNormKernel`), and `Z(F)^1` acts by the
  identity (`ValuationBuildingData.normalizerAction_centralizer_eq_one`, KP
  Axiom 4.1.4 (A 1)).
- `smul_eq_smul_of_mk_eq`: two points of `N(F)` with the same class in
  `W̃^0 = N(F)/Z(F)^0` (`P.IwahoriWeylGroup`) act in the same way on the apartment.
- `parahoric_le_pointwiseFixer`: **the parahoric subgroup `P_Ω = Z(F)^0 · G(F)^♯_Ω`
  (`P.parahoric Ω`, KP Definition 7.4.1) fixes the image of `Ω` in the reduced building
  pointwise.** The factor `Z(F)^0` lies in each `K_y` (`map_mem_compactStabilizer`). For
  `x ∈ Ω`, `G(F)^♯_Ω ≤ G(F)^♯_{x}` (`sharpFixer_anti`), and `G(F)^♯_{x}` fixes the image of
  `x` (`sharpFixer_le_fixer`).
- `normalizer_mem_pointwiseFixer_iff`: a point `n` of `N(F)` fixes the image of `Ω`
  pointwise if and only if it fixes `Ω` pointwise. `n` acts on the image of the apartment
  through its action on the apartment (`normalizer_smul_apartmentMap`), and `A(S) → B(G)` is
  injective (`KPApartmentData.apartmentMap_injective`, KP Proposition 7.6.3).
- `smul_eq_self_of_isFaceOf`: a point of `N(F)` that fixes a facet `C` of the apartment
  pointwise fixes every vertex of `C`. It acts through the affine map
  `P.normalizerAction n`, so `apply_eq_self_of_isFaceOf` applies.
