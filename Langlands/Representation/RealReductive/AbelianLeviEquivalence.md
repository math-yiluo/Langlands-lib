# Comparing inductions from an abelian Levi subgroup

`ParabolicPair.exists_cartanLeviConjugate_eq_of_equivalent` applies when the real points satisfy `IsConnectedRealPoints`, the Levi subgroup is commutative, and a θ-stable Cartan has split part equal to the parabolic split part. Suppose two finite-dimensional unitary representations of the norm-one Levi, with their exponents, give continuous multiplicative characters on the Levi by multiplying the exponential by the operator trace. If the normalized inductions are equivalent by a continuous linear isomorphism, the two characters agree on the attaching Cartan after conjugating one by a normalizer element.

## Comparing the distributions

The proof follows the finite-dimensional trace calculation of `InducedCharacterFiniteDimensionalDistribution`. It uses the pointwise trace on the norm-one Levi, which gives the required equality of inducing terms directly. Commutativity implies conjugation invariance on the Levi. The fibre sum formula at strongly regular elements and the integrated trace theorem then give the trace distribution for each normalized induction. `TraceSubquotient` transports the trace across the intertwiner. The uniqueness result of `InducedCartanCharacterReductionProof` gives equality of the two functions almost everywhere on the norm-one subgroup of the ambient group.

## Passing to the Cartan

Compare the continuous zero function to the difference of the two invariant functions using the Cartan transfer result of `InducedCartanCharacterReductionProof`. Regular points have full Haar measure on the Cartan. The representatives from `CartanLeviWeylRepresentatives` thus give equal sums almost everywhere over a fixed nonempty finite set of normalizer elements. The ambient discriminant is nonzero there. The Levi discriminant is constant because the adjoint action is trivial, and is nonzero by the defining choice of its coefficient. Cancelling these factors gives sums of continuous characters, so equality holds everywhere.

By linear independence of distinct multiplicative characters, the multiplicity functions of the two lists coincide. The proof encodes the multiplicities as finitely supported sums of singleton functions, allowing repeated characters. Choose any character on the first list and a matching one on the second, then change variables by the inverse of the first conjugation.

## Passing to the whole Levi

`exists_levi_conjugation_of_equivalent` assumes additionally that the norm-one subgroup is the whole ambient group. Choose a θ-stable Cartan containing the split Lie subalgebra, using `RankOneParabolicCompact`. Its elements centralize the split part and so lie in the Levi Lie algebra. Every Levi element acts trivially there, as the Levi is commutative. Differentiating this commutation along exponentials shows that the Levi Lie algebra is also commutative. The defining maximality property of the parabolic split part now identifies it with the split subspace of this Cartan. Every Levi element belongs to the corresponding Cartan subgroup because it has norm one and acts trivially on the Cartan Lie algebra. The first result therefore compares the characters on the whole Levi.
