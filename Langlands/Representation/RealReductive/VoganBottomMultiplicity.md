# From bottom cochains to bottom multiplicities

`VoganThetaParabolic.CompactResolution` describes the resolution data needed to pass from compact cochains to derived induction. It consists of an exact resolution of the restriction of the induced compact test, projectivity of its terms in the coefficient universe, and linear equivalences of their arrow spaces to the compact cochain spaces for each intermediate module. The results here assume such data.

`CompactResolution.equiv` applies `IsDerivedRightAdjointValue.test_resolution` to the Zuckerman map. Vanishing of the compact cochain spaces away from the standard degree transfers to the arrow spaces by the given equivalences. The identification of maps from the induced test with compact intertwiners then computes the multiplicity space in the derived output by the single remaining cochain space.

For `BottomTest.intertwiners_equiv`, let \(W\) have the required grading scalar and \(X\) be a standard induction of \(W\). A bottom test for \(\mu,\tau\) and a compact resolution for \(\tau\) give an equivalence
\[
  \operatorname{Hom}_K(\tau,X)\simeq \operatorname{Hom}_{K\cap L}(\mu,W).
\]
Indeed, `Coinduced.realization` lets the proof replace the intermediate right adjoint by the compact finite coinduced model. The bottom cochain calculation for its determinant-twisted input gives both vanishing and the identification in the standard degree.

Finally `refined_of_compactResolution` assumes existence of a compact bottom for every fine label and a compact resolution for every compact type in the indicated universe. It uses equality of finranks under the preceding equivalence to supply the multiplicity-one hypothesis of `coveredFamily_refined`. This is an internal reduction for the covered family of standard modules.
