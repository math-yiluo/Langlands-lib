# Base change of represented Harris CM points

For a map of algebraically closed field spectra over the CM field,
`cmFieldPointClassPullback` first compares the source identity geometric point
with the target identity pushed to the source. It then pulls back the normalized
polarized class at that pushed point. The comparison uses the compatibility of
geometric-point families, and the second map uses the polarized pullback with
its aligned point triangle.

`representedCMFieldPointEquiv_baseChange` identifies this map with
precomposition of a represented point. The proof combines naturality of the
representing isomorphism in the test scheme,
`disconnectedClassTowerConnectedIso_naturality`, and
`unpointedClassTowerPullback_evaluation`. The evaluation isomorphisms at the
two source points agree through `geometricFamilyEvaluationIso_comparison`.
