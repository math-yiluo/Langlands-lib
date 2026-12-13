# Descent from products of split block diagrams

`ClosedFactors` augments the factorization of `WeilBlockDiagram` by requiring closed diagonal and triangular inclusions in every component. `ClosedFactors.product` retains this information on the dependent sum of the indexing sets by using `Factors.product`.

To prove `IsPointProduct.mono`, compare two points of the source after projection to each factor. Commutativity of the squares and cancellation of the monomorphisms on the factors give equality of these projections. The point product property then gives equality of the two points. Applied to the two inclusions, this supplies the monicity needed by `Diagram.presentation`. Over a surjective étale base map, `ClosedFactors.descend` applies `IsBlockBorelPair.of_presentation` to the resulting split block presentation, obtaining the relative properties downstairs for any finite index set.
