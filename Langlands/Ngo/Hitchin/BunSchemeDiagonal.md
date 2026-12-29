# Isomorphism schemes of bundles on a curve

`Langlands.Ngo.Hitchin.BunSchemeDiagonalStatement` states a representability
property of `bunStack X G` for a smooth affine group scheme `G` on a proper
smooth curve `X` over a field. The group need not be commutative. The test
scheme `T` over the field is arbitrary.

For two bundles `x` and `y` on the curve over `T`, the presheaf
`Stacks.diagonalFiber` on schemes over `T.left` assigns to each test the
morphisms between the restricted bundles. They are all isomorphisms since
the fibres are groupoids. The conclusion asks for one scheme `I` locally
of finite presentation over `T.left` and a natural isomorphism from its
scheme Yoneda presheaf to this presheaf. It imposes no smoothness condition
on `I`.

## Origin and use

This is the diagonal form of the representability step in
`ExtensionPresentationStatement`. On the curve over `T` the isomorphisms
between the torsors form an affine scheme of finite presentation by fppf
descent from simultaneous trivializations, where the scheme is a copy of
the group. The family of global isomorphisms is its functor of sections
along the proper smooth curve. One geometric route is to represent sections
by their graphs, using projectivity of smooth proper curves over a field
and the open locus in a Hilbert scheme where the projection of the graph
is an isomorphism. This reasoning motivates the statement for arbitrary
smooth affine groups. It uses no extension of structure group.

For a chart over `U` and a bundle over `T`, apply the assertion to their
pullbacks to `U × T` over the field. `Stacks.pointFiberSchemeIso` then
gives the point fibre by composition with the second projection. When `U`
is locally of finite type over the field, the projection is locally of
finite presentation by base change. The same follows for the point fibre.
This module states the diagonal assertion and contains no proof of it.
