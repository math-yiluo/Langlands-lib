# Relative cohomology of fixed vectors and of all vectors of a smooth representation

The module `Langlands.Shimura.LevelRelativeCohomologyColimit` compares the relative Lie algebra
cohomology of the vectors fixed by a subgroup `U` with that of all vectors. The maps
`H^q(𝔤, K; W^U ⊗ E) → H^q(𝔤, K; W ⊗ E)` induced by the inclusions are compatible with
translation, and for a smooth representation they are injective when `U` is compact open. For a
smooth representation and a finite-dimensional Lie algebra `𝔤`, every class of
`H^q(𝔤, K; W ⊗ E)` has a preimage in `H^q(𝔤, K; W^U ⊗ E)` for every subgroup `U` inside a
suitable open subgroup, which depends on the class. If moreover every open subgroup of `G`
contains a compact open subgroup, it follows that `H^q(𝔤, K; W ⊗ E)` is the union of the
injective images of the groups `H^q(𝔤, K; W^U ⊗ E)` over compact open `U`. The module does not
assume this and states only the version with an open subgroup; in the application the
cofinality of the levels in the open subgroups is a separate hypothesis
(`Langlands.Shimura.SmallLevelRelativeCohomologyTower`). This is the algebraic step behind the
passage from Matsushima's formula at a fixed level to its form for the limit over levels
(Harris–Taylor 2001, §III.2, printed p. 103, where the limit of `H^i(X_U, L_ξ)` is computed
from the relative cohomology of all automorphic forms).

## Setting

`σG` is a representation of a group `G` on a complex vector space `W`, commuting
(hypotheses `hK`, `hL`) with a representation `σK` of `K` and an action `σL` of a complex Lie
algebra `L` on `W`; `P` is a Harish-Chandra pair for `(K, L)` and `(ξK, ξL)` an action of the
pair on a second space `E`. For a subgroup `U` of `G`, the `U`-fixed vectors `W^U` carry the
restricted actions `fixedLevelGroupAction` and `fixedLevelLieAction` (module
`Langlands.Shimura.LevelHeckeRelativeCohomology`). For `g` with `g⁻¹ U' g ⊆ U`, the map
`fixedLevelTranslateCohomology g : H^q(P; W^U ⊗ E) → H^q(P; W^{U'} ⊗ E)` induced by translation
of fixed vectors is defined in the module `Langlands.Shimura.PEL.HarrisTaylorCMNaturalRelativeComparison`.

## A lemma on cocycles

`HarishChandraPair.mk_mem_range_cohomologyMap_of_forall_mem_range`: let `ι : V' → V` be an
injective coefficient intertwiner and `z` a relative cocycle with values in `V ⊗ E`. If every
value of `z` lies in the image of `ι ⊗ 1`, then the class of `z` lies in the image of the map
`H^q(P; V' ⊗ E) → H^q(P; V ⊗ E)` induced by `ι ⊗ 1`. The proof factors `z` through the linear
equivalence of `V' ⊗ E` with the image of the injective map `ι ⊗ 1` (injective because `ℂ` is
a field, so `E` is flat), and checks that the factored map is again a relative cochain
(`mem_cochains_of_compAlternatingMap`) and a cocycle (the Chevalley–Eilenberg differential
commutes with `ι ⊗ 1`, `chevalleyEilenbergDifferential_compAlternatingMap`).

## The maps from fixed vectors

In the namespace `Langlands.Shimura.LevelHecke`:

- `fixedLevelInclusion U` is the inclusion `W^U → W` as a coefficient intertwiner, and
  `fixedLevelLeg U : H^q(P; W^U ⊗ E) → H^q(P; W ⊗ E)` the map it induces.
- `fixedLevelLeg_comp_translate` and `fixedLevelLeg_translate_apply`: if `g⁻¹ U' g ⊆ U`, then
  `fixedLevelLeg U' ∘ fixedLevelTranslateCohomology g = σ(g) ∘ fixedLevelLeg U`, where `σ(g)` is
  the action `P.tensorCohomologyRepresentation` of `g` on `H^q(P; W ⊗ E)`. Both sides are
  induced by the coefficient map `v ↦ σG g v` on `W^U ⊗ E`, checked on pure tensors.
- `fixedLevelAverage hσ U`, for a smooth `σG` and a compact open level `U`, is averaging over
  `U` (`Compact.CharZero.fixedProjection`), a coefficient intertwiner `W → W^U` because averaging
  commutes with every operator commuting with `σG` (`Compact.CharZero.averageMap_commute`).
- `fixedLevelLeg_injective`: for smooth `σG` and compact open `U`, `fixedLevelLeg U` is
  injective. Averaging restricts to the identity on `W^U`
  (`Compact.CharZero.fixedProjection_fixed`), so `fixedLevelAverage ⊗ 1` is a retraction of
  `fixedLevelInclusion ⊗ 1` (`tensorRightCoefficientIntertwiners_retraction`), and a coefficient
  map with a retraction induces an injective map on relative cohomology
  (`cohomologyMap_injective_of_retraction`).

## Every class comes from a level

For smooth `σG` (every vector is fixed by an open subgroup):

- `exists_openSubgroup_mem_range_rTensor`: every element of `W ⊗ E` lies in the image of
  `W^U ⊗ E` for every subgroup `U` inside some open subgroup `O` (induction on tensors; for a sum
  take the intersection of the two open subgroups);
- `exists_openSubgroup_forall_mem_range_rTensor`: the same for a finite set of elements;
- `exists_openSubgroup_alternatingMap_mem_range`: for finite-dimensional `L`, the values of an
  alternating map `L^q → W ⊗ E` span a finitely generated submodule
  (`finite_span_range_alternatingMap`), so all values lie in the image of `W^U ⊗ E` for every
  `U` inside some open subgroup;
- `exists_openSubgroup_mem_range_fixedLevelLeg`: hence, for finite-dimensional `L`, every class
  of `H^q(P; W ⊗ E)` lies in the image of `fixedLevelLeg U` for every `U` inside some open
  subgroup, by the lemma on cocycles above.

## The maps on the presheaf of fixed-vector cohomology

For a topological group `G`, `levelCohomologyLeg U` is `fixedLevelLeg U.subgroup`, with domain the
value at a compact open level `U` of `levelTensorCohomologyPresheaf` (module
`Langlands.Shimura.LevelRelativeCohomologyPresheaf`). The lemmas restate the results above in
these terms:

- `levelCohomologyLeg_map`: for an arrow `a : U' ⟶ U` of compact open levels with element `g`,
  `levelCohomologyLeg U'` of the presheaf map of `a` applied to `x` is `σ(g)` applied to
  `levelCohomologyLeg U x`;
- `levelCohomologyLeg_injective`: for smooth `σG`, each `levelCohomologyLeg U` is injective;
- `exists_levelCohomologyLeg_eq`: for smooth `σG` and finite-dimensional `L`, every class of
  `H^q(P; W ⊗ E)` is the image under `levelCohomologyLeg U` of some class, for every compact
  open level `U` inside some open subgroup.
