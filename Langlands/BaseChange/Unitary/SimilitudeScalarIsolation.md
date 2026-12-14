# Isolating tests with scalar transfer

`SimilitudeIsolatingTests.HasScalarTransfer` asks for a pair of fixed-coordinate charts compatible with the levels of the isolating tests in which the infinite factors satisfy `SimilitudeScalarTransfer`.

`exists_scalarIsolation` gives such tests for a realization, two prescribed local test functions, an ordinary trace representative and an adelic norm lift. The ambient local Haar measures agree with those of the realization, and the prescribed components pull back to the given functions.

The proof strengthens the isolation construction by keeping the scalar pushforward identity throughout.

* `positive_transfer` uses the construction of `exists_similitudePositiveRealMatch`. Lift a scalar function along the norm and take both self-convolutions. The convolution pushforward identity gives scalar transfer with trivial compact types, and the base function gives positivity at the specified point.
* `outside_transfer` first refines the levels of the finite data and then takes these positive matching tests in fixed real coordinates. This gives nonvanishing for the real factor as in `SimilitudeFiniteOutsideTests.exists_outside`.
* `isolate_transfer` uses the matched bumps and tensor refinements of `SimilitudeOutsideTests.exists_isolating`. The real tests and both infinite measures are unchanged when adding the stabilizing components. `FixedRealCharts.transfer` thus gives the scalar identity for charts compatible with the refined levels.
* `unit_transfer` assembles finite components as in `SimilitudeUnitOutside.isolate`. Apply it to the almost-everywhere unit data supplied by `nonempty_similitudeCofiniteUnits`, using the pulled-back local functions and the realization measures at the prescribed place.
