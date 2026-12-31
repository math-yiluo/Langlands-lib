# Hyperspecial comparison from a covering model

`HyperspecialRow.all_normalized_of_models` in `Unramified.PinnedLevi` gives the normalized comparison on every contributing diagram, using the same refined orbit index for the Lie factor and the integral. `ArithmeticReduction.multiplier_of_model` gives the equality of the row multiplier with one. These results specialize the comparison of Waldspurger §5.4 (5)–(6), pp. 154–155, in the absolute convention of Moeglin–Waldspurger I.6.3 (13).

## Input on the two pinnings

For arithmetic pinnings $D,D_0$, `CoveringLevi.MatchedPinning.ArithmeticPinning.BasedComparison` uses the scalar exponential coordinates on each side, with the character of the period $1$ equal to the identity on geometric units in the sense of the multiplicative group of the separable closure. The two based maps identify the geometric and dual frames, in opposite directions and over the canonical reindexing of the Weil groups. The inverse lattice identification must carry the reference simple indices into the original simple indices.

The reference pinning $D_0$ has the four inversion length conditions of `LeviArithmeticCalibration`. Its covering model is a `ReferenceModelCoordinates` based model on the **target** geometric rank one maps, indexed by the inverse lattice identification. In particular it includes the two extending tori, the polynomial rank one maps, the twist and origin lifts. `PairedSigns` relates the action on its coroot signs to the action on the **source** rank one maps of the dual identification, with generation on this dual side. Both families of maps thus belong to the frames used for comparing the scalars.

## Normalization

The two period characters agree because both equal the identity. `ReferencePeriodWeights` supplies the geometric and dual weights from this normalization, yielding `BasedComparison.calibration`. For the integral reference, the inverse simple index map and the two target identities of the geometric frame give the diagonal and projection formulas. `BasedModel.model` constructs the integral chart. `PairedSigns.dualInertia` applies to this same model with the weights of $D_0$ and the equivariance of the source dual cover. `IntegralReference.ofTori` then supplies an integral translate and a reference using these data. No translate or triviality of the dual inertia action is supplied separately.

The calibration identifies the continuous arithmetic scalars, and the integral reference has scalar one. `BasedComparison.scalar` and `relative` record the two equalities with one. `Modeled` allows the reference pinning to vary. Applied to the words of an arithmetic reduction, this gives `HasModel`, which implies `Calibrated` by the transport constructor. The multiplier theorem follows on a hyperspecial row. Applying `HyperspecialRow.all_normalized` gives, for each contributing diagram, a source, a conjugator, and for **every** refinement of this source the weighted factor equality and the equality of the point in the presentation with the embedded shifted point.

The comparison assumes the specified arithmetic reductions and based model data. It does not assert that every ambient pinning admits such a model comparison. The absolute product convention is unchanged, so the statements for the corrected product in `PinnedArithmeticTransfer` still apply through `calibrated_of_model`.
