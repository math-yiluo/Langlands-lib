# Reference calibration on the smaller Levi

The relative constant in `PinnedLeviComparison` belongs to a pinning on the preimage of the Levi in the ambient simply connected cover. `ReducedCalibration` gives a criterion for using an unramified reference on the simply connected cover of the derived group of the Levi itself.

Fix a positioned matching, a refinement, the root conditions and a surviving twist. One available torus placement is `placement`, which applies `correctedPlacement` to the common pair of tori. The criterion works for any placement supplied with the corresponding Levi matching. It requires `PinningWords` for the cover used in the source parameter, a reference, and a realization of the reduced pinning whose bundle agrees with that of the reference. These requirements concern the pinnings and their Weyl data.

`ReducedCalibration.relative` uses `PinningWords.normalized` from `CommonLeviReduction`. The reduction preserves the relative constant, and comparison with the reference evaluates the reduced constant as one. Under the root norms and the lift, character, adjoint and group formula hypotheses of `PinnedLeviComparison`, `scalar_one` applies `scalar_relative` to the constructed `leviData` and uses injectivity of the map from complex units to complex numbers. Thus the twist scalar is one.

`compare` replaces the relative constant in `relative_phi` by one. The normalized equality holds at every rational class and every representative of its fibre for this twist. The transporter in the weight belongs to the same representative that supplies the inverse action in the Lie argument. The criterion leaves the construction of the matching and of the common reference realization as inputs.
