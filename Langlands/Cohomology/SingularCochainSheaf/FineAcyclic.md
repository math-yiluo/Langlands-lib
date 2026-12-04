# Module sheaves with partitions of unity are acyclic on paracompact spaces

`isZero_ordinaryCohomology_succ_of_hasPartitions` proves that on a paracompact space `X`, a sheaf
of `R`-modules with partitions of unity subordinate to every locally finite open cover
(`HasPartitions`, module `Langlands.Cohomology.SingularCochainSheaf.Partition`) has zero
ordinary cohomology in every positive degree. This is the acyclicity of fine sheaves on
paracompact spaces.

## Transport of partitions

- `PartitionOfUnity.map` and `HasPartitions.map`: an additive map of endomorphism groups that
  preserves the identity and vanishing on open sets carries partitions of unity to partitions of
  unity.
- `vanishesOn_of_epi`: vanishing on an open set passes along an epimorphism of sheaves that
  intertwines two endomorphisms. Sections of the target are locally images, so the image
  endomorphism kills them locally, hence globally.
- `disc F` has partitions whenever `F` has (`hasPartitions_disc`, through `discMap`). So does the
  cokernel `discQuot F` of the germ embedding `F ⟶ disc F` (`hasPartitions_discQuot`, through
  the induced maps `quotMap` on cokernels).

## Dimension shifting

The proof is by induction on the degree, for all sheaves with partitions at once:

- degree `1`: embed `F` into an injective sheaf `I`. By the lifting theorem
  `surjective_global_of_hasPartitions`, global sections of `I` surject onto global sections of
  `I / F`. Since the first derived functor of global sections vanishes on `I`, the connecting
  map shows that it vanishes on `F`;
- degree `n + 2`: use the short exact sequence `0 ⟶ F ⟶ disc F ⟶ discQuot F ⟶ 0`
  (`shortExact_disc`). The sheaf `disc F` is flasque, hence acyclic
  (`ModuleFlasque.isZero_ordinaryCohomology_succ_of_isFlasque`). So the connecting map from
  degree `n + 1` of `discQuot F` onto degree `n + 2` of `F` is an epimorphism, and `discQuot F`
  has partitions, so the induction hypothesis applies.

The connecting maps are those of the Library's long exact sequence of right derived functors
(`DerivedPlus.rightDerivedδ`, `DerivedPlus.epi_rightDerivedδ_of_isZero`).
