# Maps of level relative cohomology induced by intertwiners

The module `Langlands.Shimura.LevelRelativeCohomologyIntertwiner` proves, in the namespace
`Langlands.Shimura.LevelHecke`, that a linear map intertwining all the actions in the setting of
`Langlands.Shimura.LevelRelativeCohomologyPresheaf` induces a morphism of the presheaves
`levelTensorCohomologyPresheaf`.

## Setting

Let `G` and `K` be groups and `L` a complex Lie algebra. The space `W` carries a representation
`σG` of `G`, a representation `σK` of `K` and an action `σL` of `L`, with `σG` commuting with
the other two (`hK`, `hL`); the space `V` carries `τG`, `τK`, `τL` with the same commutation
(`h'K`, `h'L`). Let `f : W →ₗ[ℂ] V` intertwine the three actions (`hfG`, `hfK`, `hfL`). Let `P`
be a Harish-Chandra pair for `(K, L)`, `(ξK, ξL)` an action of the pair on a space `E`, and
`q` a degree.

## Results

- `map_mem_fixedVectors`: `f` maps the `U`-fixed vectors of `W` to `U`-fixed vectors of `V`, for
  a subgroup `U` of `G`.
- `fixedLevelIntertwiner ... U` is the restriction `W^U → V^U` of `f`, as an element of
  `coefficientIntertwiners` for the actions of `(K, L)` on fixed vectors
  (`fixedLevelGroupAction`, `fixedLevelLieAction`); `fixedLevelIntertwiner_apply_coe` records
  its value.
- `fixedLevelIntertwinerCohomology ... P ξK ξL q U` is the map
  `H^q(P; W^U ⊗ E) → H^q(P; V^U ⊗ E)` given by `cohomologyMap` of the tensor product of this
  intertwiner with the identity of `E` (`tensorRightCoefficientIntertwiners`).
- `fixedLevelIntertwinerCohomology_translate`: for subgroups `U`, `U'` and `g ∈ G` with
  `g⁻¹ U' g ⊆ U`, the map at `U'` composed with `fixedLevelTranslateCohomology g` equals
  `fixedLevelTranslateCohomology g` composed with the map at `U`. The proof checks the equality
  of the two composite coefficient intertwiners on pure tensors `v ⊗ e`, where it is `hfG g`, and
  applies `cohomologyMap_comp`.
- For a topological group `G`, `levelTensorCohomologyPresheafMap` is the natural transformation
  `levelTensorCohomologyPresheaf σK σL hK hL P ξK ξL q ⟶
  levelTensorCohomologyPresheaf τK τL h'K h'L P ξK ξL q` with these components at the compact
  open levels; naturality is the previous lemma for the element of an arrow.
  `levelTensorCohomologyPresheafMap_app_hom` records the components, and
  `isIso_levelTensorCohomologyPresheafMap_app` shows that a component is an isomorphism when the
  map on relative cohomology at that level is bijective.

## Origin

This is the functoriality in the coefficient module of the relative Lie algebra cohomology
defined by its cochain complex in Borel and Wallach, *Continuous Cohomology, Discrete Subgroups,
and Representations of Reductive Groups*, 2nd ed., I.1.2 (relative cochains of `𝔤` modulo `𝔨`,
printed p. 8) and I.5.1 (the complex of a `(𝔤, K)`-module, printed p. 16), applied to the
vectors fixed by compact open levels. It is internal to the Library: the source does not state it for levels.
