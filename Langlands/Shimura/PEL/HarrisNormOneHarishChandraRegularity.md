# The norm-one regular set in Harris matrix coordinates

`HarrisNormOneHarishChandraRegularityStatement` identifies the regular set
defined by minimal generalized adjoint fixed dimension with the locus of
simple complex spectra at every real place. The statement takes one
norm-one point with simple spectra to attain the minimum.

The proof uses `adjointGeneralizedFixedDimension_normOne` and
`adjointZeroMultiplicity_pi` to express the dimension as a sum of
matrix commutator multiplicities. Each summand is at least the matrix
size, and the supplied regular point attains the sum of those sizes.
At equality, `matrixAdjointMultiplicity` gives a diagonal form with
distinct diagonal entries in each matrix algebra. Cayley–Hamilton
shows that the diagonal entries are roots of the original
characteristic polynomial, whose degree forces those roots to be simple.
The converse is `isHarishChandraRegular_normalized` on a norm-one point.
