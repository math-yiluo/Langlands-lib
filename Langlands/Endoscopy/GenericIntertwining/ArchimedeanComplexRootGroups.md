# Complex root planes from positive matrix root groups

`RootModel.ComplexRootGroups` records a continuous homomorphism from
$\mathrm{SL}_2(\mathbb C)$ for each positive absolute coroot. Its upper
coordinate must be a topological embedding. The two triangular coordinates
must have images exactly the exponentials of the two indicated ray spaces.
It carries the unitary subgroup into the maximal compact, and its diagonal
reads as the coroot torus in the defining complex matrix representation.
These are hypotheses on the matrix realization.

The construction reduces `RootModel.ComplexPlanes` to these hypotheses.
`SplitMatrices.torus_exp` exponentiates a diagonal split matrix entry by
entry, using the integer power rule for the complex exponential. Thus an
identity on the matrix torus gives the group identity for every positive
real diagonal by injectivity of the defining representation.

For a standard Levi, `ComplexRootGroups.signed` obtains negative parameters
by conjugation by the image of the rank one Weyl element. This element is
unitary, so conjugation preserves the compact condition. It exchanges the
triangular images and inverts the diagonal, which negates all the lattice
exponents. With full split center, `SplitShape` and `EvenEntries`, the
positive direction coverage theorem gives `ComplexRayCharts`. Its basis
construction produces one Cartan-paired choice on all rays. Finally
`ComplexRootGroups.exists_planes` uses `ComplexRayBases.both` for every
signed parameter, including the minus sign in the upper coordinate. It
requires the frame to read the defining matrices so the diagonal identity
also holds in the frame on the unit circle.
