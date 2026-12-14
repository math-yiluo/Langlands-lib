# Assembling similitudes along a product algebra embedding

Suppose a ring map from a product of algebras with involutions to an algebra with involution respects the involutions and the scalar maps, with a ring isomorphism on the product of scalar rings. `AlgebraInvolution.assemble` maps a tuple of similitudes to one similitude by applying these maps to the underlying units and multipliers. The similitude relation follows componentwise.

When the algebra map is injective, so is the homomorphism on similitudes. `mem_range_assemble` identifies its image by membership of the algebra element alone in the range of the embedding. The scalar isomorphism recovers the unit multiplier. The product of the adjoint of the lifted element and the inverse multiplier maps to the inverse by the similitude equation, so injectivity reflects both inverse identities and the equation. This is the product version of the lifting argument in `SimilitudeLift`.
