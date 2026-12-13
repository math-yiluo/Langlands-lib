# Nested products of block coordinates

`Langlands.GroupScheme.BlockPointModel.Factors.product` takes a compatible product decomposition of the ambient, triangular and diagonal groups and a factor diagram for each component. It returns a factor diagram on the dependent sum of the component index sets. This permits differing numbers of factors, as arise from the embeddings of several multiplier rings.

The construction is internal to the point description in `BlockPointProduct` and `WeilBlockDiagram`. On each test, compose the outer bijection with the family of inner bijections and uncurry the resulting functions. Associativity of composition identifies this with projection along the composite maps and gives the three compatibility squares. `IsPointProduct.baseChange` transports the outer product condition through the adjunction on points, using its naturality in the group.
