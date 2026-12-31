# Recovering the root spectrum from outward crossings

This is a geometric reduction for the archimedean split case of AGIKMS, Theorem 1.8.1, motivated by the use of reduced products in §§2.1–2.3. `RootSpectrum.OutwardSteps` requires a weighted split chart on each chamber crossing that removes a ray positive in the base chamber. Neither a chart on the reverse crossing nor a second pinning condition is required.

For a nonzero coefficient space on which the zero Levi acts by scalars, `OutwardCharts.exists_phase` exposes any base-positive ray between adjacent chambers. It transports the diagonal and axis of the supplied chart to the base pair. Aligning the chart with these transported coordinates lets `PhaseChart.exists_weight` and `WeylLift.phaseWeight_iff` recover the compact weight on the original representation.

`OutwardCharts.exists_spectrum` chooses these data on the base-positive rays. On their negatives it inverts the phase, negates the axis and takes the dual weight. `RayPhase.neg` and `Weight.opposite` verify detection. The trace condition gives nonzero axes, and axis uniqueness and dual involutivity give the two sign identities. There are no tests off the root set.

Conversely, `OutwardCharts.weighted` works for every detected spectrum. It aligns each supplied outward chart with the detected phase and axis and transports the weight to the coefficient representation at the first label. Evaluating that weight on any continuous linear form gives the required split chart.
