# The Frobenius graph at an imaginary exponent

The map `frobeniusSectionToLp` sends a smooth section of the minimal
parabolic induction at the Hermitian-dual exponent to its compact
restriction as a Haar square-integrable function. When that exponent is
equal to its Hermitian dual, the diagonal of the invariant compact
Hermitian pairing gives an invariant norm for this restriction. The
Frobenius Hilbert evaluation also preserves the norm under translation
because it intertwines the given unitary action.

The theorem `exists_frobeniusLpSection_of_imaginary` applies
`HilbertIsometricGraph.exists_equivariantSection` to these two maps.
The Frobenius evaluation has dense Hilbert image because it contains
the compact-finite vectors. The first coordinate of the graph section
commutes with compact translations, by continuity from the dense pairs.
Its image has the minimal Levi covariance since this condition defines
a closed subspace of Haar square-integrable functions.

To identify a preimage from its Haar class, test the second coordinate
against the compact-finite Hilbert vectors. On the dense pairs these
tests are the Haar inner products of the first coordinate against the
compact Frobenius sections. Both expressions are continuous on the
graph, so the pairing identity holds there. Thus if a smooth induced
section has the Haar class given by the first coordinate of the graph
section of \(v\), its Hilbert evaluation is \(v\).
