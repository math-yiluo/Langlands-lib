# Trace forms and signed squares at infinity

`AdelicTwist.HasTraceCasimir` asks that the signed sum of squares of a
given family of tangent vectors be the Casimir of a single nondegenerate
complex bilinear form. It also specifies a formula for that form. For
each complexified place choose an algebraic matrix representation and a
nonnegative real coefficient (in the complex order). Evaluate its
differential on the corresponding component of each tangent vector.
The form is the weighted sum of the traces of the matrix products.
The equality in the enveloping algebra and nondegeneracy are hypotheses.

This criterion is derived from the Cartan calculation in `HeckeCasimir`
and the trace Gram calculation in `CasimirTraceGram`. In
`CartanCasimir.of_trace_sum`, cyclic invariance of trace and the
commutator formula give symmetry and invariance. The resulting invariant
form gives a Cartan Casimir by `ofInvariant`. The images of the Cartan
basis commute because the Cartan is abelian. Real weights then imply the
required nonnegativity.

`AdelicTwist.HasTraceCasimir.hasCartanCasimir` applies this argument to
each split Cartan with a basis given componentwise by cocharacters.
`complexifiedTangentCoordinates_lie` and `complexMatrix_lie` transport
the bracket to the matrix commutator. The real weights follow from
`realWeights_cocharacter` applied separately at each place. This proves
the Cartan condition for the same signed squares, without choosing a
different trace form for different Cartans.
