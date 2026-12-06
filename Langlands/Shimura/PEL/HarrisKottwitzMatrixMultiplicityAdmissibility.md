# Admissibility of the distinguished matrix multiplicity action

The signature unitary product comes from Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties* (1992), Section 1,
printed p. 655. Restricting its product decomposition to the testing compact
subgroup splits that subgroup into the distinguished compact subgroup and
the compact complement.

`HarrisMatrixMultiplicityAdmissibilityStatement` gives admissibility of the
distinguished compact action on the multiplicity space of a continuous matrix
type of the compact complement in a signature-matrix Hilbert realization.
Admissibility means finite dimensionality of the intertwiner space for every
continuous matrix representation of the testing compact subgroup.

The proof tensors a continuous matrix test representation of the distinguished
compact subgroup with the complement type, using the two compact projections
to define the resulting action of the full testing compact subgroup. Every
linear coefficient of this tensor action is continuous. On pure tensors the
coefficient is the evaluation of a continuous bilinear form on the two
matrix-vector orbit maps. Addition extends continuity to every tensor.

A distinguished intertwiner into the multiplicity space gives an intertwiner
from this tensor representation to the full Hilbert realization. On a pure
tensor it evaluates the multiplicity tuple for the first vector on the second
vector using `multiplicitySpaceEquiv`. The distinguished intertwining equation
controls the first factor, and the defining compact-complement intertwining
equation of a multiplicity tuple controls the second. Evaluation on all pure
tensors determines the distinguished intertwiner. This gives a linear
injection into the finite-dimensional intertwiner space supplied by
`finiteDimensional_intertwiningMap_of_isAdmissible`.
