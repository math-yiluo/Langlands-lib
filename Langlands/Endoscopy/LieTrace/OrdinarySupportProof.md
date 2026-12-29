# Finite fibres and support bounds for ordinary Lie transfer

`ordinaryBounds` proves `OrdinaryBoundsStatement`. For connected reductive
groups over a characteristic-zero nonarchimedean local field, the given
ordinary geometry supplies both `OrdinaryFinite` and the cutoff comparison
between `ordinarySource` and `ordinaryTarget`.

Apply `ordinaryBoundsReduction` with the following inputs.

* `chartCutoff` gives an invariant clopen exhaustion with a character
  integrality test on each torus chart.
* `chartCompactness` bounds the stable saturations of the integral charts
  modulo rational conjugacy for each nonzero scale.
* `torusCharts` gives rational torus charts for geometrically toral rows.
* `semisimpleReps` gives finite transversals in the stable classes of
  these rows.
* `diagramFibres` supplies finite transversals for the diagram relation in
  both directions.

For each row element $y$, the forward fibre and the stable class of $y$
have finite sets of rational orbit representatives. For a regular source
element $z$, this also holds for the reverse fibre and for the stable class
of each element of that fibre. The charts used for the stable classes need
no regularity hypothesis.

Given a compact source set, the reduction takes a finite subcover by
source cutoffs and multiplies their nonzero integral scalings to get one
scale $c$. The target cutoff $U_c$ selects the rows with $y\in U_c$.
Integrality passes in both directions along a diagram, so every row with
a source orbit meeting the given compact set is selected. On each side
one compact set meets every rational orbit of the selected points.
On the target side this includes selected rows with empty source fibre,
since the entire stable class of $y$ belongs to $U_c$ when $y$ does.
Conversely, a rational conjugate of a target representative can belong
to $U_c$ only for a selected row. This proves `AdmitsCutoffs` for all
choices of representatives. Comparison of Fourier kernels is a separate
input to transfer.
