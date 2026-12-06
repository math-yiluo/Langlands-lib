# The multiplier-one realization of a Harris summand

Let \(P\) be a Hilbert realization for the Harris real similitude group with
central character and a unitary action on the norm-one section. Let \(S\) be a
subspace of its \(K_\infty\)-finite vectors stable under \(K_\infty\) and the
complex Lie algebra. The construction restricts the multiplier-one action to
the Hilbert closure of the image of \(S\).

Kottwitz uses the decomposition of the Harris discrete series into irreducible
\((\mathfrak g,K_\infty)\)-modules in his remarks on the real Euler–Poincaré
term. The Hilbert realization below prepares a summand for the square-integrable
setting of Borel–Wallach, Chapter II, §5. It uses the actual subgroup of multiplier
one, which is the open part of the norm-one section where the multiplier is positive.
See Kottwitz (1992), p. 659, and [Borel–Wallach (2000), Chapter II, §5][BW].

## Constructions and results

`harrisMultiplierOneInclusion` includes the multiplier-one subgroup into the
norm-one section. The proof of `isOpenEmbedding_harrisMultiplierOneInclusion`
identifies its range with the positive-multiplier part of the section.
`isHaarMeasure_comap_harrisMultiplierOneInclusion` pulls Haar measure back along
this inclusion for the Borel structures.

`harrisSummandAction` is the action on the Hilbert closure.
`isContinuousRepresentation_harrisSummandAction` proves joint continuity and
`inner_harrisSummandAction` proves preservation of the inner product.
`harrisSummandCompactAction` restricts the action to the compact factor of
multiplier one. `isFiniteVector_harrisSummandAction_iff` identifies its finite
vectors with the image of \(S\). `memLp_harrisSummandAction` transfers any
\(L^p\) bound for the original compact-finite matrix coefficients to those of
the summand for the pulled-back measure.

`isTopologicallyIrreducible_harrisSummandAction` proves topological
irreducibility when \(S\) is irreducible for the restricted \(K_\infty\) and
complex Lie actions.

## Lean proof

The orthogonal projection lemma in `HarrisPacketSummandRealization` gives
invariance of the closure. The inclusion into the ambient Hilbert space is an
injective compact intertwiner, so it detects compact finiteness. Compact-finite
recovery then gives the identification with \(S\). The pushforward of the
pulled-back Haar measure is the restriction to the range of the subgroup
inclusion. Restricting the ambient \(L^p\) matrix coefficients to that range gives
the claimed bound.

For irreducibility, let \(M\) be the image in the ambient space of a closed
invariant subspace of the closure. Its preimage in \(S\) is \(K_\infty\)-stable
because normalization sends \(K_\infty\) into the multiplier-one subgroup and
the remaining positive scalar acts by the central character. The same
normalization sends sufficiently small real exponential curves into that open
subgroup. For a vector in \(M\), orthogonal projection onto \(M\) fixes its
orbit along such a curve near the identity. Differentiating this equality and
using complex linearity gives Lie stability of the preimage. If the preimage is
all of \(S\), closedness supplies the whole closure. If it is zero, the
projection of each vector of \(S\) into \(M\) is compact-finite by unitarity
and belongs to the image of \(S\) by recovery. These projections are zero, so
continuity forces the projection to vanish on the entire closure.

[BW]: https://doi.org/10.1090/surv/067
