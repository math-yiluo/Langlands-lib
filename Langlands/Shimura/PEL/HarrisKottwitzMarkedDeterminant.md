# The determinant condition on a marked abelian scheme

`MarkedTwist` records a prime-local isomorphism from the arithmetic twist to the source abelian scheme for which relative Frobenius followed by this isomorphism induces the specified rational endomorphism.

For a marking of a stable lattice in a crystalline comparison, `markedDeterminant` assumes such a twist for the conjugated Frobenius and the shifted signature of the crystalline point. It deduces the determinant condition on the source for the actual order action `markedAction`, over the given geometric trait point.

The twist supplies a period basis via `VirtualTwist.exists_periodBasis`. The equality `traitCMTriple_period` changes the exponent of Frobenius on each basis vector from the degree of the test extension to the geometric period. The coefficient embedding of the frame and its fixed-field property give descent, and relative dimension is invariant under the rational marking. Hence `orderPeriod` applies with the conjugation formula for `markedAction`. Finally `markingShift_spec` compares the residue maps in `OrderPeriod.determinant_of_shift`. This implements the signature step in the lattice argument of Kottwitz, *Points on some Shimura varieties over finite fields*, §16, using the cotangent convention in the Dieudonné realization.
