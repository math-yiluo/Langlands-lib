# Compact open subgroups of the standard Levi subgroups of p-adic `Sp_{2n}` and `SO_{2n+1}`

The module shows that every open subgroup of a standard Levi subgroup of
`SplitBC.points b n F` contains a compact open subgroup of that Levi subgroup. Here
`SplitBC.points b n F` is the group of `F`-points of `Sp_{2n}` (`b = .sp`) or of `SO_{2n+1}`
(`b = .oddSO`) over a p-adic field `F`, and `SplitBC.standardParabolic F c` is the standard
parabolic decomposition attached to the cut `c`.

- `Langlands.Plancherel.StandardIntertwining.compactCofinal hM L`: let `G` be a locally compact
  non-archimedean topological group and `M` a closed subgroup. Then every open subgroup `L` of
  `M` contains a compact open subgroup `L'` of `M`.
- `splitBC_isClosed_levi F c`: the Levi factor `M_c` of `SplitBC.standardParabolic F c` is
  closed in `SplitBC.points b n F`.
- `splitBC_exists_isCompact_openSubgroup_le_levi F c L`: every open subgroup `L` of `M_c`
  contains a compact open subgroup of `M_c`.

## Source

A. J. Silberger, *Introduction to harmonic analysis on reductive p-adic groups*, Mathematical
Notes 23, Princeton University Press (1979), §0.4, p. 7, treats the topology on rational
points. In §1.2, p. 17, he states that every identity neighbourhood in a totally disconnected
group in his sense contains a compact open subgroup. The module derives the assertion for
the closed Levi subgroups from local compactness and the non-archimedean group structure.

## Proofs

The general cofinality result is `StandardIntertwining.compactCofinal` in
[StandardIntertwiningIntegral](../../Representation/Plancherel/StandardIntertwiningIntegral.md).
A closed subgroup `M` inherits local compactness and the non-archimedean group structure.
Every open subgroup of `M` contains a compact open subgroup by
`openSubgroupContainsCompactOpen`.

`splitBC_isClosed_levi`. The Levi factor is the preimage, under the inclusion of
`SplitBC.points b n F` into the general linear group, of the block-diagonal Levi subgroup of the
self-dual block shape `SelfDualBlocks.shape (SplitBC.cutLabel b c)` of the cut. That subgroup is
closed (`Langlands.GeneralLinear.BlockShape.isClosed_leviSubgroup`): it is the image of the
continuous retraction of the parabolic subgroup onto its Levi factor.

`splitBC_exists_isCompact_openSubgroup_le_levi` combines the two.
