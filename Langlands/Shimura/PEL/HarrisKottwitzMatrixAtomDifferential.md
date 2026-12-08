# Matrix differential and compact-finite coordinates of an atom

The compact-complement Lie algebra is presented in reversed matrix indices
in `HarrisKottwitzMatrixComplementLieGroup`. The restriction
`harrisMatrixComplementLieRestriction` uses those indices. Its composite
with the inclusion deletes the distinguished coordinate.
`harrisMatrixAtomDifferential` applies the complement Lie action on a
finite-dimensional atom inside the compact-finite space, then takes its
matrix in the same orthonormal basis as `harrisMatrixAtomType`.

The complement coordinate of a real-form exponential is the exponential of
the projected tangent. At the distinguished coordinate this follows from
the exponential of zero. At each other coordinate the two exponentials have
the same matrix. Taking the inner product of the Hilbert orbit derivative
with a basis vector gives the corresponding entry of the atom differential.

For a unitary `HarrisMatrixRealRepresentation` over finitely many places,
let the compact-complement atom be finite-dimensional and contained in the
compact-finite space. The ambient representation is topologically
irreducible. `IsotypicHilbertEvaluation` gives a surjective isometric group
intertwiner from the Hilbert sum of `dim X` copies of the distinguished
multiplicity space onto the ambient Hilbert space, where `X` is the atom.
Applying `HarrisKottwitzMatrixProductIntertwiner` with the atom differential
identifies the full compact-finite Lie action with the distinguished
coordinate actions and the compact-complement matrix action.
