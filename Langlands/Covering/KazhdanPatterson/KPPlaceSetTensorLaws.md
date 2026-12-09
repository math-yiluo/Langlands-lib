# Global laws of a restricted tensor product on the number field cover

The module `Langlands.Covering.KazhdanPatterson.KPPlaceSetTensorLaws` derives, for the number field
cover of `GL_r(𝔸_K)` given by a restricted product cocycle `D` over the tame levels, the global
laws of a restricted tensor product `f = D.restrictedTensor F` (`KPPlaceSetRestrictedTensor`) from
local laws of the factors `F v`. These are the laws that define the induced space
`borelInducedFunctions` (the space `𝓕_*(ω')` of Kazhdan and Patterson, *Metaplectic forms*, Publ.
Math. IHÉS 59 (1984), §II.1, p. 109) and the condition (b) of `IsKPSphericalPureTensorOutside`.
Throughout, `F` satisfies `IsGenuineLocalFactors χ F`. All declarations are in the namespace
`Langlands.KazhdanPatterson`.

- `IsGenuineLocalFactors.restrictedTensor_mul_mem_liftedLevelAway` (theorem): if `F v` is right
  invariant under the lifted level `D.liftedLevel v` for every `v ∉ S`, then `f` is right invariant
  under `D.liftedLevelAway S`, the image of the families that lie in the lifted levels and are
  trivial at the places of `S` (`IsGenuineLocalFactors.restrictedTensor_mul_coverMap`).
- `IsGenuineLocalFactors.restrictedTensor_kpAdelicLocalProduct_mul` (theorem): the left law. Let
  `H v` be subgroups of the local covers whose restricted product `H̃_*` lies over the diagonal
  torus, `ω'` a continuous character of `H̃_*`, and let every `F v` transform on the left under
  `H v` by the local character `λ_v = kpLocalSphericalCharacter D H hB ω' v`. Then
  `f(m e) = ω'(m) δ_B^{1/2}(m) f(e)` for `m ∈ H̃_*`. Writing `m = D.coverMap x` with `x v ∈ H v`,
  `IsGenuineLocalFactors.restrictedTensor_coverMap_mul` gives the factor `∏ᶠ_v λ_v(x v)`, which is
  `ω'(m) δ_B^{1/2}(m)` by the product formula `kpLocalSphericalCharacter_productFormula`.
- `IsGenuineLocalFactors.restrictedTensor_unipotentLift_mul` (theorem): if every `F v` is left
  invariant under the canonical local lift `kpLocalUpperUnipotentLift` of the upper unitriangular
  group, then `f` is left invariant under the block lifts `U.lift h X` of every unipotent lift
  family `U`, because each block lift is the image of the family of the canonical local lifts
  (`UnipotentLiftFamily.lift_eq_coverMap_kpRestrictedUpperUnipotentFamily`).
- `IsGenuineLocalFactors.hasFiniteLevel_restrictedTensor` (theorem): finite level. Let `N v` be
  open neighbourhoods of the identity of the local covers with `D.liftedLevel v ⊆ N v` for almost
  all `v`, and let every `F v` be right invariant under the elements of `N v` (at an infinite place
  `w`, under those lying over the identity). If the lifted levels are open at almost all places,
  then `f` has finite level (`HasFiniteLevel`): it is right invariant under the elements near the
  identity of the adelic cover whose image has trivial archimedean component. The image under
  `D.coverMap` of the box `∏_v N v` is an open neighbourhood of the identity (`D.coverMap` is an
  open quotient map for `D.adelicTopology`); an element `D.coverMap z` of it with trivial
  archimedean component has `z_w` over the identity at the infinite places, and
  `IsGenuineLocalFactors.restrictedTensor_mul_coverMap` applies.
