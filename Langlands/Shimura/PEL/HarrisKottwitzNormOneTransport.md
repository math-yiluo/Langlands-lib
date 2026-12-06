# Transport of unitary actions to the real similitude group

`harrisReindexedNormOneChart` composes the positive-multiplier chart
`harrisNormOneChart` with `harrisUnitaryPlaceReindex`.
`transportNormOneAction` pulls an action back through a topological
group isomorphism with the norm-one group and extends it by
`extendNormOneAction`. For the reindexed chart the source action can
act on every unitary factor, including the compact factors away from
the distinguished real place.

Joint continuity pulls back through the chart. Surjectivity makes
invariant subspaces for the source and the pulled-back action coincide.
The split-centre extension adds scalar operators, and its central
character test reduces to the intersection of the centre with the
norm-one subgroup.

On the norm-one subgroup the extended action agrees with the pullback,
so it preserves the inner product if the source action does.
`memLp_transportNormOneAction_coeff` pushes a two-sided sigma-finite
Haar measure forward through the chart. The measurable equivalence
carries sigma-finiteness and pulls the matrix coefficient back in
\(L^2\). For the Harris norm-one group, `isMulRightInvariant_normOne`
supplies the right invariance of the Haar measure.
