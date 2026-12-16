# Diagonal lifts for the covered standard Levi

`kpLeviShape m hs` forms the ordered shape with successive sizes $m_i+1$ and total given by `hs`. This convention matches the indexing in `KPLeviPresentation.HasBlockLifts`. Its `indexEquiv` enumerates the coordinates consecutively.

`KPLeviDiagram.hasBlockLifts` gives both lifts needed for `HasBlockLifts.detectsOutside` when the ambient map is a Levi power map and the ambient scalar subgroup contains the compact level scalars. The ambient model must use the specified projection, level and cover degree. No block normalization is needed here, since the lift of a compact block scalar uses identity elements on the product side.

* `IsKPLeviPowerMap.exists_torus` restricts a diagonal of powers of the uniformizer to each block. Each such determinant is the uniformizer raised to the block sum, hence an $n$th power by divisibility. The range condition on the power map gives a preimage. `leviEmbedding_diagonalUnits` identifies its ambient projection.
* `exists_kpLevelScalar` lifts a family of integral units by the normalized splitting on the ambient group. Its Levi projection is the block scalar tuple, which is central in the linear Levi. For the family supported on one block, `kpLeviUnitDiagonal_eq` identifies the diagonal by its coordinates. The half modulus on the lift is trivial by `halfModulus_eq_one_of_mem_compactOpen`.

The common pairs of `KPLeviInducedPresentation` then give the desired elements by `KPLeviDiagram.power` and `KPLeviDiagram.lift` respectively.
