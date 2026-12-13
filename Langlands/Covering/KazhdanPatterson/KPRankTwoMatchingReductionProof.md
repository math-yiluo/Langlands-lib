# From matching pairs to the signed spherical identity

`kpRankTwoMatchingReduction` proves the [conditional reduction](KPRankTwoMatchingReductionStatement.md).
It uses [local matching](KPRankTwoLocalMatching.md) and the [comparison on
matching pairs](KPRankTwoMatchingComparison.md) as hypotheses.

Use the exceptional set from the global hypothesis. For any allowed finite
enlargement and supplied local lifts, the character lift conditions give
admissibility and irreducibility of the linear components. Apply the global
hypothesis with those components and the supplied covering Haar measures.
At each finite place the completion embedding gives characteristic zero,
and `WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect` verifies the
local coefficient convention. Local matching therefore gives a fixed
nonzero scalar $d_v$ and a matching linear test for every covering test,
using the linear measures from the global comparison.

Substituting these tests multiplies the linear coefficient by $\prod_v d_v$.
The resulting right side is a nonzero multiple of the product of the
supplied covering traces. The left factors have nonzero intertwining maps
into the quotient $L^2$ space by isotypy. Right translation preserves its
inner product. Thus [product occurrence](KPWeightedOccurrence.md) gives one
summand equivalent at every selected place to the prescribed tuple.
Keep this summand, including its discrete subspace and outside-place lifts.
Its product trace equals the target product trace by invariance under
equivalence.

The existential spherical comparison permits a singleton covering family.
For each spherical variable use the scalar algebra $ℂ$ and the identity
character on both indices of `Option Unit`. The entire index set is the
distinguished fibre. Use normalization one and coefficients given by the
positive covering trace and the negative target trace. Conjugation of a
scalar realizes the required adjoint, and its norm gives a uniform bound.
The two terms cancel after every finite product of evaluations, so the
required sum converges and equals zero.
