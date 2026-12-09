# Scalar cokernels of associated sheaves

`etaleAssociatedScalarCokernelIso` compares the scalar cokernel of an extended
associated sheaf with the associated sheaf of the corresponding module quotient.
The inputs are a finite geometric étale torsor, a commutative-ring homomorphism,
and an equivariant quotient of the extended representation. An isomorphism of
underlying modules identifies this quotient with the cokernel of multiplication
by the chosen scalar and identifies their projections.

The forgetful functor on actions reflects the cokernel cofork. Association
preserves that cofork by `etaleAssociatedFunctorPreservesFiniteColimits` and
sends scalar multiplication of the identity to the same scalar multiplication by
`etaleAssociatedFunctor_map_smul`. The isomorphism of scalar-extension functors on
the given torsor then gives the comparison. The equation
`etaleAssociatedScalarCokernelIso_projection` identifies the composite with the
sheaf cokernel projection as the canonical scalar-extension map followed by
association of the equivariant quotient map.
