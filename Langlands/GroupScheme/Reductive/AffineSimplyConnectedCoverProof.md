# Simply connected central covers over a general base

Module `Langlands.GroupScheme.Reductive.AffineSimplyConnectedCoverProof`.

## Result

`affineSimplyConnectedCentralCover` proves `AffineSimplyConnectedCentralCoverStatement`
(module `Langlands.GroupScheme.Reductive.AffineSimplyConnectedCoverStatement`). Let `A` be a
commutative ring and `G` a reductive group scheme over `Spec A` whose geometric fibres are
semisimple. Then there is a central isogeny `π : C ⟶ G` from a reductive group scheme `C`
over `Spec A` whose geometric fibres are simply connected. This is the existence part of
B. Conrad, *Reductive group schemes*, 2014, Exercise 6.5.2(i), for an affine base.

## Proof

The proof applies `ModelCoverFamily.affineSimplyConnectedCentralCover` (module
`Langlands.GroupScheme.Reductive.SimplyConnectedCoverFromModels`) to the family
`pinnedModelCoverFamily` defined here. That theorem covers `G` étale-locally by charts
isomorphic to pullbacks of pinned split models. It takes the given cover of each chart model
and glues these covers by étale descent. The gluing data come from lifts of the overlap
isomorphisms of the models.

`pinnedModelCoverFamily : ModelCoverFamily` assigns to a pinned affine model `M` whose
geometric fibres are semisimple:

- the group `M.scCover.group` of its simply connected cover model, with the homomorphism
  `M.scCoverHom : M.scCover.group ⟶ M.group` (module
  `Langlands.GroupScheme.Reductive.PinnedCoverModel`). `M.scCover.group` is reductive
  (`M.scCover.reductive`) and has simply connected geometric fibres
  (`M.scCover_isFibrewiseSimplyConnected`). `M.scCoverHom` is a central isogeny
  (`M.scCoverHom_isCentralIsogeny`).
- lifts of comparisons: every isomorphism `e : M_T ≅ N_T` between pullbacks of two such
  models to a common scheme `T` lifts to an isomorphism of the pulled-back cover groups
  compatible with `e`. This is `AffinePinnedModel.exists_iso_lift` (module
  `Langlands.GroupScheme.Reductive.PinnedCoverComparisonLift`). It reduces the lifting of
  arbitrary comparisons to the canonical pinned comparisons
  `ComparisonLabel.representative`, in both directions. Those lift by
  `AffinePinnedModel.hasLift_representative` (module
  `Langlands.GroupScheme.Reductive.PinnedCoverFixedLift`).

## Declarations

- `pinnedModelCoverFamily : ModelCoverFamily.{u}`: the family described above.
- `affineSimplyConnectedCentralCover : AffineSimplyConnectedCentralCoverStatement.{u}`.
