# The smallest submodule and the irreducible Hilbert subrepresentation

`HilbertRepresentation.closureOfSubmodule` takes a stable subspace of the
canonical Harish-Chandra module to the closure of its image in the ambient
Hilbert space. `existsUnique_of_smallest_submodule` proves that an admissible
Hilbert representation with a smallest nonzero Harish-Chandra submodule has a
unique irreducible subrepresentation, with uniqueness as a subspace.

This is a consequence of the closure and recovery results in
`HarishChandraClosure` and `AdmissibleFiniteVectorsSmoothProof`. The closure
of the smallest nonzero submodule is invariant. It is nonzero since pulling it
back recovers the original submodule. Conversely, every nonzero closed invariant
subspace is the closure of its own Harish-Chandra intersection, so that
intersection is nonzero and contains the smallest submodule. Hence the closure
we constructed is contained in every nonzero closed invariant subspace.

The restricted Hilbert action on this closure is irreducible by minimality.
Any isometric intertwining embedding of an irreducible Hilbert representation
has nonzero closed invariant range, which must contain the closure. Its inverse
image of the closure is then a nonzero closed invariant subspace of its source,
so the embedding has exactly that closure as its range. This argument uses no
unitarity of the ambient action.
