# Shrinking a pointed chart

This restriction argument for the support step of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.6 allows [pointed Picard data](BoundedPointedChart.md) to be used on a smaller open. It is useful for imposing a bound on the defect after choosing the geometric model.

`chartPullComp` lifts the composition isomorphism of derived pullbacks to bounded constructible complexes using the fully faithful inclusion. Thus two pullbacks preserving the perverse heart have a composite preserving the heart, and `chartRestrictComp` identifies the resulting objects in the heart.

`PointedAction.HasLiftedCaps.shrink` works for any map into the chart. The image in the ambient geometric base can only decrease, so all ambient fibre tests remain valid. Every support meeting the smaller image also meets the larger one, and inclusion between the underlying supports stays the same. This gives the simple column tests for exactly the same cap-compatible retracts.

For an open immersion preserving the heart, `PointedAction.IsOpenLatticePart.shrink` first constructs the arithmetic stable grading using component reduction and Frobenius compatibility. The [universal property of the open invariant part](PointedOpenInvariants.md) identifies the original family with the restriction of this grading. Restrict this isomorphism further and use `chartRestrictComp`. Apply the open invariant property to the composite immersion and transfer it to the restricted family by `PresentsInvariants.of_iso`.

`HasPointedPicardData.shrink` keeps the ambient base, flat map, stratification, pointed action, pairing and dimension. It restricts the Picard realizations to the smaller image and uses both preceding arguments. The new family may be any family isomorphic in every degree to the restriction of the original one.
