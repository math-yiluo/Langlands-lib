# Inverse image of associated sheaves on sites

Both sites have binary products. The continuous site functor `F`
preserves them, and `L` is the supplied left adjoint to direct image by
precomposition on module sheaves. The inverse-image comparison for
sections over the product with the cover commutes with coefficient maps
and deck pullbacks. It therefore maps the invariant diagram for the cover
action to the corresponding invariant diagram after applying `L`.

For an arbitrary deck group the associated-sheaf morphism is the limit
comparison followed by the map of invariant limits. When the deck group
is finite, `L` preserves finite limits, and the product comparison on
the given coefficients is invertible, this morphism is an isomorphism.
Finiteness lets the finite-limit argument apply to the category indexing
the invariants.

For constant module coefficients, both sites admit sheafification of
module presheaves, and `F` sends the chosen terminal object `t` to a
terminal object. The right adjoints of the two constant-sheaf functors
are evaluation at these terminal objects. Precomposition identifies the
evaluations, giving the constant-sheaf isomorphism used in the comparison.
The resulting comparison commutes with simultaneous cover and coefficient
maps. This follows by composing with the invariant inclusion, where the
maps are the product comparison, pullback on cover sections, and the
original coefficient map.

This extends the finite-torsor construction in
`EtaleInverseImageVaryingSystem` to an adjunction over a site functor
with the stated properties.
