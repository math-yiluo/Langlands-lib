# Spherical matching and the maps on trace charts

## Local hypothesis

`HasSphericalTestMatching D` fixes the central simple unitary datum `D`.
At each rational prime unramified in its CM field, take an unramified
chart and right-invariant Haar measures on the two local groups giving
the chart levels volume one. For every spherical base change `B` on the
chart and every rational level Hecke function `φ` on the linear side,
the hypothesis requires `IsMatchingAt` for the function transported to
the division group and the complex-valued function associated to `B.hom φ`.
This uses the regular norms of `IsMatchingAt`. It requires no comparison
at singular norms.

## From tests to maps

`isMatchingAt_standard_of_matching` applies the hypothesis after
identifying the product with the standard test at one completion and
units elsewhere. For `isMatchingAt_tuple_of_matching` the input varies
independently at **every** completion. The proof expands the division
product, moves the rational cast through the product, and uses the
completion projection formula and `splitTupleCorner_apply` factor by
factor. `unitaryTupleCorner_apply` identifies the other function with
the transfer of the same product.

Given existence of spherical base change and compatible levels and
volumes, `nonempty_primeCornerMaps_of_matching` chooses `B` and takes
the split and unitary tuple maps. The inversion formulas give their
compatibility with inversion. Injectivity for tuple characters followed
by injectivity for the split characters gives separation. Tuple matching
supplies the comparison of test functions, and
`isUnramifiedBaseChange_of_tuple_eq` gives the representation-theoretic
consequence of equality on tuples.

`nonempty_traceChartMaps_of_matching` makes these choices at each good
prime for each trace chart. It identifies the levels using the split
and unitary chart equalities and takes the volume normalizations from
the two spectra.

## Origin

This is a derived formulation of the matching input used in
`HarrisClozelStandardMatching`, `HarrisClozelTupleMatching`,
`HarrisClozelPrimeCornerMaps` and `HarrisClozelSpectrumDescent`.
The variable spherical tests enter those constructions only through
the local matching assertion above. The maps retain the entire tuple
algebra needed to separate characters.
