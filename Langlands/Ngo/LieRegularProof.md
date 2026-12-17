# The regular locus of the Lie algebra

The regularity condition is that of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §1.2, p. 10. The
stabilizer is the scheme-theoretic centralizer of §2.1, p. 29. The
codimension estimate is used in the proof of Lemma 2.1.1 on p. 30.
The argument below derives the estimate using the principal grading.

## Openness and invariance

`Chevalley.dominance` gives a conjugate of a toral vector with injective
evaluation on the Lie function algebra. Its stabilizer has dimension at
least the rank since the torus fixes the original vector. The image point
is generic. The group fibre dimension increases weakly under specialization,
so `rank_le_stabilizerDimension_of_dominance` gives the lower bound
everywhere.

Consequently the rank equality condition is a dimension sublevel set.
`LieRegularOpenness` shows that it is open by measuring the relative
dimension at the unit section of the stabilizer. The action and the
second projection give conjugate stabilizers over their common source,
which proves invariance for the chosen realization of the adjoint action.

## Codimension

Take the raising, middle and lowering vectors of the principal triple.
Their adjoint endomorphisms are $E, EF-FE, F$. Over every extension field,
the graded kernel bound for a combination with coefficients not all zero
is the dimension of the degree-zero part, equal to the character rank.
The characteristic bound needed here follows from `GoodCharacteristic`.
`finrank_ker_ad_principal_combination` transports this inequality to the
actual adjoint endomorphism over the extension. Its kernel dimension
bounds the stabilizer dimension by `LieRegularTangent`. Together with
the lower bound this proves regularity for every nonzero parameter tuple.
The argument includes the case of an empty root system and does not
require the three vectors to be linearly independent.

The complement of the regular open is a closed cone, and the displayed
family meets it only possibly at zero. The height estimate for such a
cone, applied by `three_le_stalk_of_regular_family`, gives local ring
dimension at least three at each point of the complement.
