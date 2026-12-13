# Products of block diagrams

A `BlockPointModel.Diagram` records the block labels, a coordinate model and three membership tests. The diagonal and triangular tests concern the two maps into the ambient group. The unitriangular test concerns the kernel of a specified map from the triangular group to the diagonal group. This specification makes it possible to work with the kernel of the assembled map itself.

`Diagram.product` combines single-multiplier diagrams when the three families of projections are bijective on all test points and commute with the three maps. The first two tests follow from the range formulas for `BlockPointModel.product`. For the third, `IsPointProduct.mem_kernel` detects the identity in the diagonal target by projecting to all factors. Applying each unitriangular test and collecting the multiplier equations proves the test for the product.

`Diagram.ofIso` is the case of one factor, with three given isomorphisms. `IsPointProduct.postIso` allows each factor in a product presentation to be replaced by an isomorphic one by composing the point bijection with the product of the individual bijections.
