# Selecting auxiliary types on finite slices

In the product identity modelled on Flicker–Kazhdan (1986), §28, we want
arbitrary traces on the free places and indicators of equivalence classes at
the auxiliary places. The following reduction treats the two requirements
simultaneously. It assumes finiteness of the local slices on the union of
the sets of places.

`HasKPSlicedPrescription` describes a desired vector of local traces. Its
nonzero coordinates must all give nonzero traces for one test. For each
finite list of local types, some test with the required support must realize
the vector on every index of those types. For a free test the first condition
is immediate, and the second follows by interpolation at finitely many indices
and invariance of traces under equivalence (`free`). For an auxiliary type
indicator we may use the interpolation test for the target type alone to
detect nonvanishing (`indicator`).

`HasKPRestrictedRayComparison.prescribe` imposes such prescriptions by induction
on the set of places still to be replaced by supported tests. At one of these
places use `HasKPFiniteSlices` with detectors at the other prescribed places and
the actual tests elsewhere. The resulting finite list includes the local types
of every term for which all other factors are nonzero once the ray parameter is
large enough. Interpolating there preserves every summand and the source term.
The threshold may depend on the tests.

`HasKPRestrictedRayComparison.rows` splits the resulting product into its free
and auxiliary factors. The latter product is one exactly on the simultaneous
type of the chosen index and zero elsewhere. This gives the unrestricted ray
tail identity for that row with the original index selection retained.
