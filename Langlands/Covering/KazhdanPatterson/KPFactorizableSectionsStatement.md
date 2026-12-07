# The realization of `𝓕₀(ω)` through a maximal abelian subgroup of the torus cover

The module `Langlands.Covering.KazhdanPatterson.KPFactorizableSectionsStatement` states the
transfer of the global Stone–von Neumann comparison to the sections `𝓕₀(ω)` of the Eisenstein
series of Kazhdan and Patterson (pp. 108–109): averaging over
`H̃_{*,𝔸} / (H̃_{*,𝔸} ∩ H*_k H̃_{n,𝔸} Z̃_𝔸)` identifies `𝓕₀(ω)` with the functions induced from a
quasicharacter `ω_*` of `H̃_{*,𝔸}`, compatibly with right translations and with the Borel
intertwining integrals, and turns a section that is spherical outside a finite set of places into
one that factors there as a product of normalized local spherical vectors. The statements are
`Prop`-valued definitions in the namespace `Langlands.KazhdanPatterson`; this file proves none of
them. The objects are defined in `Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction`.

## The properties

`KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε` is stated for the data of
`KPEisensteinContinuationProperties` without the measure: a restricted-product cocycle `D` over
the tame linear level with commutative coefficient group `A`, topologies on the local covers
making them topological groups with the lifted levels open at almost all places (`hOpen`) and the
projections local homeomorphisms (`hπ`), `hA : ∀ a, a ^ n = 1`, a lift `σ` of the rational
embedding (`hσ`) and a character `ε : A →* ℂˣ`. The cover carries `D.adelicTopology`. Write
`p = kpNumberFieldAdelicProjection D`, `S = kpRationalPowerCenterSubgroup D c σ`,
`U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`, `x_w = σ(GroupScheme.GeneralLinear.permGL K w)`.

Let `ω` be a character of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`,
`H` a family with `IsKPLocalMaximalAbelianFamily D H` whose restricted product
`H̃_{*,𝔸} = kpAdelicLocalProduct D H` contains `kpPowerCenterPreimage D c` (`hc`) and lies in
`kpAdelicTorusPreimage D` (`hT`), `ω' : H̃_{*,𝔸} →* ℂˣ` with `IsKPStarCharacter`, and `μ` a
probability measure on `kpStarQuotient D c σ H` (quotient topology, Borel sets) invariant under
`H̃_{*,𝔸}`. Write `hB` for `hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)` and
`Φ f = kpSectionAverage p H̃_{*,𝔸} S hB ω' μ f`, so that
`Φ f (g) = ∫ (ω'(h) δ_B^{1/2}(h))⁻¹ f(h g) dμ`. Then:

1. **Integrability.** For `f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω` (`𝓕₀(ω)`) and every
   `g`, `kpSectionAverageIntegrand p H̃_{*,𝔸} S hB ω' f g` is integrable for `μ`.
2. **Isomorphism.** There is a linear isomorphism `e` from `𝓕₀(ω)` onto
   `borelInducedFunctions p U H̃_{*,𝔸} hB ω'` (`𝓕_*(ω')`: continuous, smooth in the archimedean
   directions, of finite level, with `f(h u g) = ω'(h) δ_B^{1/2}(h) f(g)` for `h ∈ H̃_{*,𝔸}` and `u`
   in the lifted unipotent radicals) with `e f = Φ f`.
3. **Right translations.** `Φ (y ↦ f(y x)) (g) = Φ f (g x)` for all functions `f` and all `x`, `g`.
4. **Level.** For `f ∈ 𝓕₀(ω)` and `x` in the cover, `f` is right invariant under `x` exactly when
   `Φ f` is.
5. **Intertwining integrals.** Suppose the exponent `λ` of `ω` (`IsKPEisensteinExponent`)
   satisfies `IsKPEisensteinDominant λ` (`λᵢ - λᵢ₊₁ > 1`). Let `μA` be an additive Haar measure on
   `𝔸_K` with `IsCovolumeOneAdeleHaar μA`, `w` a permutation, `H'` the conjugate
   `x_w H̃_{*,𝔸} x_w⁻¹` (given as a subgroup with an equation), contained in
   `kpAdelicTorusPreimage D` (`hT'`), `ω'' : H' →* ℂˣ` with `ω''(x_w h x_w⁻¹) = ω'(h)`, and `μ'` an
   `H'`-invariant probability measure on `H' ⧸ S.subgroupOf H'`. Then for every `f ∈ 𝓕₀(ω)` and
   every `g`,

   `borelIntertwiningIntegral U μA w (Φ f) g = kpSectionAverage p H' S hB' ω'' μ' (borelIntertwiningIntegral U μA w f) g`,

   with `hB' = hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)`: the intertwining integral
   `I_w f (g) = ∫ f(x_w⁻¹ ñ g) dn` of `Langlands.Covering.GenuineBorelConstantTerm` commutes with
   the averages, the target data being the Weyl-transformed subgroup and character.
6. **Factorization.** Let `T` be a finite set of places such that every place `v ∉ T`
   - lies in `kpNumberFieldTamePlaces n` (finite, `|n|_v = 1`),
   - has open lifted level `D.liftedLevel v`,
   - has `D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v` (the lift of the integral torus lies
     in `H v`), and
   - has `ω'` trivial on `D.localEmbedding v m` for `m ∈ D.liftedLevel v ⊓ H v` (`ω'` unramified
     at `v`).

   For every `f ∈ 𝓕₀(ω)` with `f(g · D.localEmbedding v k) = f(g)` for all `v ∉ T`,
   `k ∈ D.liftedLevel v` and `g`, there are a function `φ` on the families `(x_v)_{v ∈ T}` of
   local elements at the places of `T` and functions `F v` on the local covers, with
   `IsKPNormalizedSphericalVector D hOpen hπ hA σ hσ H hB ω' v (F v)` for every `v ∉ T`, such that

   `Φ f (D.coverMap x) = φ((x_v)_{v ∈ T}) · ∏ᶠ_{v ∉ T} F v (x_v)`

   for every restricted family `x` of local elements.

## The statement

`KPFactorizableSectionsStatement` asserts the properties for the cover of Kazhdan and Patterson,
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` with its rational splitting
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor`, with the
binders of `KPEisensteinContinuationStatement` except the measure, for every injective character
`ε : μ_n(K) →* ℂˣ`; `hA` is the fact that the elements of `μ_n(K)` have order dividing `n`.

## Comments on the formulation

- **Range of the intertwining clause.** Kazhdan and Patterson use the intertwining integrals where
  they converge absolutely. The clause is stated for `λ` with `λᵢ - λᵢ₊₁ > 1`, the range of
  absolute convergence of all the intertwining integrals at once (Godement's range), in which
  `KPEisensteinContinuationProperties` identifies the intertwining integrals with their
  continuation. In this range both sides converge absolutely and Fubini's theorem applies, since
  `|ω'| = |ω|` on the compact quotient.
- **The conjugate subgroup.** `H'` and `ω''` are the Weyl-transformed data. The inclusion
  `H' ≤ kpAdelicTorusPreimage D` is a premise (`hT'`); it holds because conjugation by a
  permutation matrix preserves the diagonal matrices.
- **Factorization.** Kazhdan and Patterson write `f_*` as a finite sum of pure tensors
  `⊗_v f_{*,v}` whose components at almost all places are the normalized spherical vectors
  (p. 109). The statement groups the components at the places of `T` into one function `φ` of
  `(x_v)_{v ∈ T}`; a finite sum of such products with the same spherical factors is again one
  such product, so one product is asserted. Splitting `φ` further into a finite sum of products
  over the places of `T` requires finiteness under the maximal compact subgroup at the
  archimedean places, which `𝓕₀(ω)` does not impose. The conditions on the places outside `T`
  are those under which the normalized spherical vector exists: at a tame place where `H v`
  contains the lift of the integral torus and `ω'` is unramified, the function
  `h n k ↦ ω'(h) δ_B^{1/2}(h)` on `H v · N_v · K_v`, extended by zero, is well defined.

## The expected proof

1. **Integrability and the isomorphism.** For `f ∈ 𝓕₀(ω)`, the function `h ↦ (ω'(h) δ_B^{1/2}(h))⁻¹ f(h g)`
   is constant on the cosets of `S ∩ H̃_{*,𝔸}` (`H̃_{*,𝔸}` is commutative, and `ω'` agrees with
   `ω₀` there (`IsKPStarCharacter`), so `ω' δ_B^{1/2}` is there the character `ω₀ δ_B^{1/2}` by
   which `f` transforms under `S`, `δ_B` being trivial on the rational torus by the product
   formula), hence
   a continuous function on the compact quotient. The isomorphism is the comparison of
   `KPAdelicStoneVonNeumannStatement` applied, for every `g`, to the function
   `t ↦ δ_B^{-1/2}(t) f(t g)` on `H̃_𝔸`; the transformation law under the lifted unipotent
   radicals and smoothness in `g` pass through the integral over the compact quotient.
2. **Right translations** follow from associativity, and **level** from the injectivity of `Φ`
   on `𝓕₀(ω)` and item 3.
3. **Intertwining.** For `h' = x_w h x_w⁻¹`, `x_w⁻¹ ñ h' g = h x_w⁻¹ (h'⁻¹ ñ h') g`; the change of
   variables `ñ ↦ h'⁻¹ ñ h'` on `N_w(𝔸_K)` produces the modulus that turns `δ_B^{1/2}(h')` into
   `δ_B^{1/2}(h)`. Exchanging the integrals (absolute convergence) and identifying the two
   invariant probability measures through conjugation by `x_w` gives the equality.
4. **Factorization.** By continuity, `Φ f` is right invariant under the product of the lifted
   levels outside `T`. At `v ∉ T`, the Iwasawa decomposition writes `x_v = t n k` with `t` in the
   local torus cover. If `t ∉ H v`, some element of the lifted integral torus has a nontrivial
   commutator with `t`, and since `ε` is injective and `ω'` unramified at `v`, both `Φ f` and the
   spherical vector vanish there; if `t ∈ H v`, both are multiplied by `ω'(t) δ_B^{1/2}(t)`. With
   `φ((x_v)_{v ∈ T}) = Φ f` at the image of the family equal to `x` on `T` and to `1` elsewhere,
   and with elements at distinct places commuting, the product formula follows.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1,
  pp. 107–109 (PDF pp. 74–76): the characters `ω₀`, `ω_*`, the integral defining `f_*` and its
  decomposition into pure tensors with spherical components at almost all places; Proposition
  II.1.2 for the intertwining integrals; Chapter I for the local spherical vectors. Registered
  source `kazhdan-patterson-1984-metaplectic-forms`.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

## Provenance

The transfer, its compatibility with the intertwining integrals and the factorization follow
Kazhdan and Patterson, pp. 108–109. The range of the intertwining clause, the grouping of the
places of `T`, the explicit conditions on the places outside `T`, and the description of the
local spherical vectors through the embedding of the local covers are choices of this
formalization.
