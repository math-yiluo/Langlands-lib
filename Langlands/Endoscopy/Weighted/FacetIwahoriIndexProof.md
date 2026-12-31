# Index of a lifted Iwahori double coset

`iwahoriIndex` proves `IwahoriIndexStatement` of `FacetHeckeFormula`
in a single field. The reduction `iwahoriIndex_of_alcoveIndex` conjugates
the full pointwise alcove fixer by the lift. The directed comparison
`alcoveIndex` replaces the resulting index by the corresponding Lie
lattice index. The segment calculation in `FacetLatticeWalls` uses
`Iwahori.wallProduct` to evaluate each local lattice index as a product
of wall parameters, giving `Transport.param` over the separating walls.
