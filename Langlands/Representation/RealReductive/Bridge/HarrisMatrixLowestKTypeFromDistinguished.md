# Reduction of the matrix lowest compact type to the distinguished place

`HarrisMatrixLowestKTypeFromDistinguishedStatement` says that the
one-place lowest compact type theorem implies the corresponding matrix
theorem with any finite set of compact-complement places.
`harrisMatrixDiscreteSeriesLowestKType_of_distinguished` proves the
implication.

Choose a finite-dimensional compact-complement atom inside the
compact-finite space of the matrix representation. Its distinguished
multiplicity representation inherits the discrete-series test for Haar
measures and the scalar infinitesimal character of the coefficient at the
distinguished place. Apply the one-place assertion to this multiplicity
representation. Extend the resulting integral grading by increasing
matrix indices at every compact place. A coefficient highest weight vector
for this grading satisfies the one-place highest weight equations under
restriction to the distinguished Lie algebra.

The isotypic coordinate equivalence of `HarrisKottwitzMatrixAtomDifferential`
reduces the compact highest weight equations to two requirements. Each
coordinate satisfies the distinguished highest weight equations. Applying
any linear functional on the distinguished compact-finite space to all
coordinates gives a scalar vector satisfying the compact atom equations.
The converse uses linear functionals to separate the distinguished
vectors. At the predicted lowest weight, the compact weights agree with
the atom weight by `harrisMatrixAtomHighestWeight_eq_coefficient`. Writing
each coordinate as a multiple of the one-place generator gives a scalar
vector on the compact atom line. The product line is spanned by the tuple
obtained by scaling the one-place generator by each coordinate of an atom
generator.

For the weight bound, a nonzero coordinate gives the distinguished
positive-root sum. A linear functional nonzero on that coordinate gives a
nonzero scalar vector of the compact atom with the given weight at the
compact places. Its weight equals the coefficient weight at every such
place. The noncompact root shift vanishes there, so extending the
distinguished root coefficients by zero gives the required sum.
