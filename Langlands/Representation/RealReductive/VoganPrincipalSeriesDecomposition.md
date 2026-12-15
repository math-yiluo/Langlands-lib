# Finite decomposition of the unitary stage

`VoganUnitaryStage.innerSeries` is normalized induction inside the zero Levi
of the outer pair. It uses the pullback of the given coefficient along the
inclusion of the inner zero Levi and the restriction of the exponent to the
inner split component. This implements the unitary part of the construction
in Vogan, *Representations of Real Reductive Lie Groups* (1981), Definitions
4.2.1–4.2.2, printed pp. 149–151.

`exists_isOrthogonalSumOf_normalizedInduction` isolates the finite-length
argument of `temperedInductionDecomposition` for an ambient group of inner
type, an irreducible unitary coefficient and an imaginary parameter. The
coefficient is admissible. Its Harish-Chandra space is nonzero by density,
and the zero Levi is of inner type. The scalar action of the enveloping
center therefore gives a character. Choose a theta-stable Cartan by
conjugacy and a Harish-Chandra parameter for this character. The induced
infinitesimal character theorem and admissibility of induction then give
finite length by `infinitesimalCharacterFiniteLength`. The imaginary
parameter ensures unitarity, so `unitaryFiniteLengthDecomposition` gives
closed invariant orthogonal subspaces spanning the Hilbert space. Restrict
the action to each subspace and use its inclusion as the isometric embedding.
The supremum of the ranges being top gives surjectivity of the sum map.

For `unitaryStageOfNonpositive_decomposition`, the image condition on the
inner zero Levi makes the inclusion onto the original zero Levi surjective.
Thus the pullback preserves irreducibility as well as unitarity. Apply the
preceding result in the outer zero Levi, which is itself of inner type.
The inner exponent is imaginary by `unitaryStageOfNonpositive_imaginary`.
This yields unitarity and a finite orthogonal sum for the inner series
whenever the original coefficient is irreducible unitary and the real
exponent is weakly negative on all positive root duals.
