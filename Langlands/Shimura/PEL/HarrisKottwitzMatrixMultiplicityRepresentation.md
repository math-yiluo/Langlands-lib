# The distinguished matrix multiplicity representation

The multiplier-one signature product and the discrete-series test used in
Kottwitz's packet occur in Section 1 of *On the λ-adic representations
associated to some simple Shimura varieties* (1992), printed pp. 655 and 657.
The distinguished factor acts on the multiplicity space of a compact-complement
type in a Hilbert realization of this product.

`harrisMatrixMultiplicityRepresentation` packages this action as a
`HarrisMatrixRealRepresentation` on the distinguished factor. The full
realization must be unitary, and the continuous compact-complement type must be
irreducible and unitary with nonzero multiplicity. The multiplicity space is a
closed submodule of a finite Hilbert sum, so it is complete. Joint continuity
follows from continuity of the full action and the factor inclusion.
Irreducibility follows from the isotypic multiplicity-space theorem and the
signature product decomposition. The coordinate Lie action gives the
Harish-Chandra pair axioms and the exponential derivative, and the tensor
intertwiner comparison gives admissibility.

`HarrisMatrixMultiplicityRepresentationStatement` compares the discrete-series
tests on the two realizations for a finite index type and Haar measures on the
full group, distinguished factor and compact complement. The underlying action
of the distinguished realization is the multiplicity action, so
`harrisMatrixMultiplicitySquareIntegrability` applies directly.
