# Naturality of the infinite and finite adelic factors

Let `f : H ⟶ G` be a morphism of affine group schemes over a number field `F`. Projection to the infinite adeles and to the finite adeles commutes with the map on adelic points. `Langlands.Global.infinite_map'` and `Langlands.Global.AdelicGroupPoints.finite_map` express these identities by naturality with respect to the two coefficient projections.

Under the product decomposition the image of the pair `(a, b)` is the pair of its images under the infinite and finite point maps. `Langlands.Automorphic.GroupSchemeFunctions.map_pair` proves this using the two projections. [The adelic product decomposition](AdelicGroupProduct.md)
