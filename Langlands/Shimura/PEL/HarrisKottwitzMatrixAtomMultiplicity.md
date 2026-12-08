# The distinguished multiplicity representation of a compact-complement atom

Let \(X\) be a finite-dimensional subrepresentation of the compact complement
in a Harris signature-matrix representation \(R\).
`harrisMatrixAtomType` writes the action on \(X\) in an orthonormal basis.
These matrix coefficients are continuous and give unitary matrices if \(R\)
is unitary. If \(X\) is minimal nonzero, its matrix type is irreducible and
the basis tuple gives a nonzero vector in the multiplicity space.
`harrisMatrixAtomMultiplicity` applies the matrix multiplicity construction
to this type when \(R\) is unitary and \(X\) is minimal nonzero.

`hasCommonInfinitesimalCharacter_harrisMatrixMultiplicity` applies to any
matrix type of the complement. The centre of the distinguished factor maps
into the centre of the full enveloping algebra. The finite-vector coordinate
maps intertwine the distinguished Lie actions, so each coordinate inherits
the scalar on a central element. Equality in every coordinate gives the
scalar action on the multiplicity space.

These are consequences of the compact-complement type construction in
`HarrisKottwitzMatrixComplementType` and the multiplicity character comparison
in `HarrisKottwitzMatrixMultiplicityPacket`. Keeping the type tied to \(X\)
allows its basis to be used for both the group and the differentiated actions.
