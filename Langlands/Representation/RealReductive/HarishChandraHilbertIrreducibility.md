# Hilbert irreducibility from the Harish-Chandra module

`harishChandraMapOfIntertwiner` restricts a continuous linear intertwiner of
Fréchet representations to the smooth \(K\)-finite vectors. The map sends a
finite-dimensional \(K\)-orbit span to a finite-dimensional orbit span. It
commutes with each real exponential difference quotient and its limit, so it
commutes with all iterated derivatives and preserves the continuity of their
orbit maps. The restriction intertwines the compact action and the complex Lie
action, the latter by complex linearity from the real derivatives.

`HilbertRepresentation.isIrreducible_of_harishChandra` applies this construction
to the orthogonal projection onto a closed invariant subspace of a unitary
Hilbert representation. Unitarity makes the projection equivariant, as proved by
`starProjection_commutes_of_invariant`. The range of the restricted projection
is a \((\mathfrak g_{\mathbb C}, K)\)-submodule. If the Harish-Chandra module is
irreducible, that range is zero or the whole Harish-Chandra module. Density of
the Harish-Chandra vectors and continuity of the projection then give the zero
subspace or the whole Hilbert space, respectively.
