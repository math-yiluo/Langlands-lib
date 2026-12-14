# Strict regular seeds from Blattner models and their Cartan trace

`IsStrictRegularSeed` combines the parameter, scalar centre action and
lowest compact type of a full-slice regular seed with the strict minimal
parabolic inequalities on its canonical Harish-Chandra module.

Let $G$ be connected and let $t$ be a compact Cartan. Given a Blattner model
at a regular Harish-Chandra parameter and `BlattnerCartanTraceStatement`,
`IsBlattnerModel.exists_strictRegularSeed` produces a strict regular seed
for the positive system of that parameter, with the original module up to
equivalence. This works for each Haar measure on the zero group with its
Borel measurable structure.

Indeed, the compact Cartan forces the zero group to equal $G$ and the split
Lie component to vanish. Thus `discreteSeriesRegularCharacter_of_fullSlice`
supplies regularity. Together with `strictCoinvariantSquareIntegrability`
and the assumed trace formula, this gives a globalization of the prescribed
parameter by `IsBlattnerModel.exists_ofParameter`. The bottom weight theorem
and `isFullSliceRegularSeed_of_equivalent_blattnerModel` give the compact type
and scalar action. The strict inequalities transfer along the equivalence
by `GKModule.IsEquivalent.hasStrictCoinvariants`.

Applying this construction to every regular model with Haar measure gives
`hasStrictRegularSeeds_of_blattnerModels`. In
`nondegenerateLimitExistenceRankOne_of_blattner`, the hypotheses are
`IntegralBlattnerConstructionStatement`, `CompactCartanIntegralCoverStatement`
and `BlattnerCartanTraceStatement`. The first two provide models on covers,
and `blattnerModelDescent` brings them down to $G$. The resulting strict
seeds give the rank-one existence statement by
`nondegenerateLimitExistenceRankOne_of_strictRegularSeeds`.
