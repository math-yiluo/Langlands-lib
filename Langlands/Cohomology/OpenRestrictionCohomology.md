# Cohomology of open subsets read on the sections of an injective resolution

Let `G` be a sheaf of `R`-modules on a topological space `T` with an injective resolution
`I`. For an open subset `U`, the cohomology of the complex of sections `I(U)` is the sheaf
cohomology `H^q(U, G|U)`, because restriction to an open subset is exact and preserves
injective sheaves. This module constructs that identification and shows that restriction of
sections to a smaller open `U' ≤ U` corresponds to pullback along the inclusion `U' → U`. When
`G` is the sheaf of locally constant `M`-valued functions, it identifies the cohomology of
`I(U)` with `LocallyConstantCohomology.lcCohomology R M U q` (module
`LocallyConstantHomotopyInvariance`), naturally in `U`.

## Restriction to an open subset

- `space U` is the open subset `U` as an object of `TopCat`, and `inclusion i` the inclusion
  `U' → U` for `i : U' ⟶ U`.
- `restrict R U` is the restriction of sheaves of modules to `U`, Mathlib's
  `IsOpenEmbedding.sheafPullback`: its sections over `V ⊆ U` are the sections over the image
  of `V` in `T`.
- `restrictIso`: this functor is isomorphic to restriction along the open inclusion viewed as a
  local homeomorphism (`TopCat.LocalHomeomorphOver.restriction`, by
  `IsOpenEmbedding.sheafPullbackIso` and `restrictionIsoOrdinary`). It is therefore additive and
  exact, and it preserves injective objects (`injective_obj_of_injective`).
- `sectionsOverIso`: sections over `U` (`HomologyPresheaf.sectionsOver`) are the global
  sections of the restriction to `U`.
- `restrictMap R i`: for `i : U' ⟶ U`, the natural map from restriction to `U` to the direct
  image along `U' → U` of restriction to `U'`. On sections it is the restriction map of the
  sheaf.

## Sections of a resolution

- `restrictResolution R I U` is the restriction of `I` to `U`, an injective resolution of the
  restriction of `G` (`DerivedComparison.mapInjectiveResolution`).
- `sectionsComplexIso`: the complex of sections of `I` over `U` is the complex of global
  sections of the restricted resolution.
- `sectionsCohomologyMap R I U q`: the cohomology of the sections of `I` over `U` maps to
  `ordinaryCohomology (space U) R q` of the restriction of `G`, through `sectionsComplexIso`
  and `resolutionComparison`. `isIso_sectionsCohomologyMap`: this map is invertible, since the
  restricted resolution is injective (`isIso_resolutionComparison_injective`).
- `sectionsCohomologyMap_naturality`: for `i : U' ⟶ U`, the map on cohomology induced by
  restricting sections from `U` to `U'` corresponds to `cohomologyPushforwardMap` along
  `U' → U` with coefficient map `restrictMap R i`. The restriction maps
  `I|U → (U' → U)_* (I|U')` form a map of complexes lying over that coefficient map, and
  `resolutionComparison_cohomologyPushforwardMap` applies.

## Coefficient maps

`cohomologyPushforwardMap_comp_map` and `map_comp_cohomologyPushforwardMap` compose a map of
coefficient sheaves on the target side, respectively the source side, into the coefficient
map of `cohomologyPushforwardMap`. They follow from naturality of the adjunction bijection and
of `cohomologyPullback`.

## Locally constant coefficients

- `toImage` and `ofImage` are the mutually inverse continuous maps between an open subset `V`
  of `U` and its image in `T`.
- `lcRestrictIso`: the restriction to `U` of the sheaf of locally constant functions on `T` is
  the sheaf of locally constant functions on `U`. `lcRestrictIso_restrictMap`: under these
  isomorphisms, `restrictMap R i` is composition with the inclusion `U' → U`
  (`LocallyConstantFunctions.comapHom`).
- `constantSheafIso`: the constant sheaf of a module `N` on a space `X`, Mathlib's
  `constantSheaf` for the open-set topology, is isomorphic to the sheaf of locally constant
  `N`-valued functions (`TopCat.constantModuleSheafIso`).
- For `e : G ≅ LocallyConstantFunctions.sheaf T R M`, `restrictCoeffIso` is the induced
  isomorphism on `U`, and `lcSectionsCohomologyIso R I e U q` identifies the cohomology of the
  sections of `I` over `U` with `lcCohomology R M (space U) q`.
- `lcSectionsCohomologyIso_naturality`: under these identifications, restriction of sections
  from `U` to `U'` is `lcPullback` along the inclusion `U' → U`.
