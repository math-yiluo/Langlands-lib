# Maps of pair modules and the size of the test module

`ModuleRep.arrows` is the complex vector subspace of linear maps
intertwining both the group and Lie algebra actions. Precomposition and
postcomposition by an intertwiner act linearly on these spaces.

The definitions of injectivity and a right adjoint value use tests in
the module universe of the given object. For comparisons with a compact
type or an induced test module, the test can have a smaller universe.
`raise` transports the two actions to a universe lift. The canonical maps
up and down intertwine and are inverse to each other.

`IsInjective.extendSmall` transports the injection and the map to be
extended, applies injectivity there and precomposes the extension with
the upward map. `IsRightAdjointValue.arrowEquiv` identifies the maps
into a right adjoint value with the maps from the restricted test into
the original module. It acts by postcomposition with the counit. The
lifted test gives existence and uniqueness of the factorization, and
evaluation on the upward images gives the corresponding identities on
the original test.
