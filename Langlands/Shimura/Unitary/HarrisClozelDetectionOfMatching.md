# Descent from detection and spherical test matching

`hasUnitaryDescent_of_detection_of_matching` takes a finite detecting family,
a stable division summand with a unique closed copy, the finite and infinite
transfer data, a coefficient and its real tests. Under the specified rank,
signature and quasi-split hypotheses, `HasSphericalTestMatching D` and
existence of spherical base change suffice for the good finite places.
The conclusion `HasUnitaryDescent` refers to a single unitary summand.

## Construction

Unpack the detecting family to recover the auxiliary and division selection
tests. Choose the two systems of spectral levels. Regroup the division factors
over the real subfield and use the Haar measure from the signature charts at
infinity in `nonempty_realBaseFactorization`. Choose a comparison set containing
the exceptional places from that factorization, the auxiliary prime and the
primes under the division pair.

Compactness of the two quotients gives trace spectra `B` and `R`. The unitary
spectrum uses the product Haar measure `signatureInfiniteHaar`. The local
measures come with right invariance and the prescribed level volumes.
`nonempty_traceChartMaps_of_matching` supplies maps for every compatible
chart at each prime outside the comparison set. The maps accept independent
tests at the completions above a prime, so one can enumerate each fibre by a
finite ordinal and use `TraceChartMaps.hasUnitaryDescent_of_spectra` with the
original detecting family and the chosen factorization.

## Origin

The proof is derived from `hasUnitaryDescent_of_detection` in
`HarrisClozelDetectingDescent`. The construction of the chart maps is the
only step there that uses the spherical fundamental lemma. The formulation
in `HarrisClozelSphericalTraceMaps` isolates the matching on regular norms
needed at that step.
