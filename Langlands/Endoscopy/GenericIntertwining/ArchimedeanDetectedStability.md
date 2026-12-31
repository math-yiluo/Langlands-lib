# Stability of detected spectra under Levi symmetry

For the split archimedean comparison in AGIKMS, Theorem 1.8.1 and §§2.1–2.3, the product of correction factors simplifies when the parameter, axes and graded factors are compatible with the return map. `RootSpectrum.Detected.stable` derives this condition from the detected spectrum, the split action on a nonzero coefficient space and a Levi symmetry preserving a nonzero continuous form. It treats both ordinary conjugation and conjugation after an inverse twist.

`PhaseCoordinate.compact` evaluates the real coordinate at $-1$ and retains the full complex circle. Restricting the character identity to these elements gives `Weight.compactGrade`. The images in `RayPhase` give a chart for this coordinate, and the axis value gives `NormalizedAxes`.

`Detected.exists_coordinates` selects the compact data for all rays. When an ambient group automorphism is a topological embedding and transports the two root images, `ChartCoordinate.match_of_images` matches the compact coordinates up to circle orientation. The coefficient return map preserves the functional, hence `LeviReturn.gradedTransport` gives equality of graded L-factors. Finally the split action determines the transformed parameter. The ordinary case applies `stable_of_normalized`, and the inverse twist case uses `stable_of_inverseTwist` with the composite action on directions.
