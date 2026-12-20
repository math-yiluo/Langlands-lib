# Auxiliary germ expansions and the class germs of the induced identity

`Langlands.Endoscopy.Weighted.Unramified.auxiliaryGerms` proves
[`AuxiliaryGermsStatement`](AuxiliaryGerms.md), the conjunction of
`LiftGermTransportStatement`, `AuxiliaryExpansionStatement` and
`ClassGermStatement`. It assembles results proved elsewhere in the Library.

- `LiftGermTransportStatement` is `liftGermTransport` of
  [AuxiliaryGermsReduction](AuxiliaryGermsReduction.md).
- `AuxiliaryExpansionStatement` is `auxiliaryExpansion_of` of the same module,
  applied to `uniformCells : UniformCellsStatement`
  ([CentralSupportProof](CentralSupportProof.md)) and to
  `equisingularDiagonal : EquisingularDiagonalStatement`
  ([EquisingularSlicesProof](EquisingularSlicesProof.md)).
- `ClassGermStatement` is `classGerm_of`, applied to the auxiliary expansions
  just obtained and to `equisingularDiagonal`.

The mathematical content is explained on the page of
[AuxiliaryGermsReduction](AuxiliaryGermsReduction.md): transport of local
support, regular spans and the diagonal germ along each translated lift; one
finite family of central cells at the class from uniform central support; on
each translated lift the Levi germs of the equisingular diagonal expansion; and
at each equisingular class the ordinary Levi germs together with lifted germs
for one stable germ shared by all nodes of the distribution tower.
