# Adjoint tests from stability of measured classes

`ClassAdjointStatement` gives an internal criterion for `RegularChart.AdjointTests` on the projected ordinary chart. It combines the Lie orbit calculation of `PrincipalAdjoint` with an ordinary sum over rational conjugacy classes. No action on the quotient measures is assumed.

Let `U` be the scaled chart of the germ model `A`, with regular distributions presented by the orbit terms `N`. The group tests in the conclusion are projected by `π`. Vanishing of all the rows `Z i` on an unprojected test `b` must imply that `π b` matches zero. Each row is a finite weighted combination of ordinary orbital sums. For each `k`, the representatives of `R` enumerate the conjugacy classes in `C k` without repetition. Assume factor one and normalization relative to the same bi-invariant Haar measure `μ`.

For every ordered pair of regular labels, assume an automorphism `c` and a linear equivalence `E` carrying the first label to the second under a permutation. They intertwine the actions, agree in the chart near one, preserve the Fourier pairing on the Lie side, and transport the measured regular orbits as in `OrbitTransport`. Assume forward preservation of each `C k` by `c`. When `c y = h⁻¹ y' h` for two representatives in that class system, the centralizer measure at `y` pushed to the group by `x ↦ h c(x) h⁻¹` must equal the centralizer measure at `y'` pushed forward by inclusion.

The conclusion gives a transformation of Lie tests permuting all regular Fourier functionals accordingly. For each test the difference of the projected chart lifts eventually matches zero. The criterion leaves the geometric action and its compatibility with the specified measures as hypotheses.
