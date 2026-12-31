# The tempered middle member in the marked integral diagram

`PacketSeries.FlagInput.ofReflection` constructs the inputs to `FlagInput.output` used for AGIKMS, Theorem 6.5.1, p. 114. This step combines the positive Jacquet calculation with the middle action in Lemma 6.4.3 on the same marked standard module.

For even Arthur length the middle inclusion is already surjective by `StarMiddle.even`. The assumed identity of the middle operator therefore gives the required value directly. For odd length `middle_data` uses the tempered key supplied by the mark. At this key the degree bound, packet and tempered hypotheses give the second character relation, distributional intertwining and multiplicity freeness by `SelectedReflection.tempered_input`. Second countability gives regularity of the Haar measure. Injectivity of the pairing and the identification with a single block reflection now give the length bound, selected multiplicity and selected action by `Central.reflection_data`.

The parabolic of the given standard module is required to be the one in the chosen standard induction. The refined model then identifies this parabolic with the coarse flag. Apply `SortedModel.Refined.jacquet` with that flag and the counts just computed to every binary change of coordinates. This supplies the Jacquet and residual fields of `FlagInput`.

The construction requires a positive flag, the specified parity-dependent realization of the middle action, and the remaining analytic and coordinate inputs of the integral diagram. In particular it assumes the packet charts, long images, local product and normalization data, compact comparisons, reordering geometry and general linear models. It does not assert existence of these inputs for each mark.
