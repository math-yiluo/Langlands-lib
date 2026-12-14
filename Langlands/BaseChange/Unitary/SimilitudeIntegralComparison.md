# Integral comparison of unit orbital sums

`SimilitudeIntegralComparison` retains a local model, the realization charts
and the two level identities at a finite place. For a fixed basis of the
cyclic extension, `eventually_nonempty` constructs these data outside a
finite set, by intersecting the existence conditions for an integral datum
and an extension order. The group isomorphisms use the integral adjoint
chart in the datum.

`base_haar` and `upper_haar` compare the matrix measures with arbitrary
ambient Haar measures giving the integral coordinate sets mass one. The
level identities show that these sets are precisely the images of the
hyperspecial subgroups. Haar uniqueness on each group of local points
identifies the normalized measures. The same two identities pull the
indicator functions back to the spherical units.

`integral_sums` takes a point regular in both the geometric sense and the
matrix sense. For any compatible finite orbital data with these ambient
normalizations it proves equality of the ordinary and twisted sums on the
integral indicators. Geometric regularity provides the centralizer measure
transport, and matrix regularity permits application of
`SimilitudeChartComparison.unitSums`.

`cofiniteUnits_of_regular` assumes the implication from geometric regularity
to matrix regularity in every such comparison. It lifts the point under
the lower group isomorphism, applies `integral_sums`, and uses
`nonempty_similitudeCofiniteUnits_of_integralSums` to pass to the projected
adelic levels. This last result is conditional on the regularity implication.
