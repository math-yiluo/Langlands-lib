# The local integration spaces of a regular row

`Fibre.orbit` uses the left quotient by the full stabilizer of a point
in a twisted space. It takes the quotient measure of `OrbitMeasure` and
the map `cosetOrbit`. The measure is σ-finite by regularity, local
compactness and second countability. The weight is a scalar times the
weighted restriction of the constant function one. This convention
includes the zero branch of `weightedOrbit` when the character is
nontrivial on the stabilizer.

`orbit_integrand` checks on coset representatives that multiplying
this weight by the test at the orbit point gives the scalar times
the weighted restriction of the test. This transfers integrability to
the fibre and identifies `orbit_eval` with the scalar times the
unnormalized orbital integral.

For `r : L.Row`, `Local.sourceFibre` takes the disjoint union over the
representatives of `r.R`, with source character and coefficients
`rawFactor`. `Local.targetFibre` takes the disjoint union over `r.T`
on the auxiliary group, with trivial character and unit coefficients.
These constructions realize the raw regular rows of
`ArchCentralProductInterpolation` in the integration spaces of
`ArchCentralFibre`. They also allow an empty source matching locus.

For finite-dimensional real models the convergence result
`Transfer.Archimedean.orbitalIntegrals` on each component gives
`sourceFibre_good` and `targetFibre_good`. The disjoint union formula
then computes the evaluations as the transfer sum and the stable
orbital integral. Thus `regular_samples` recovers the very same row
on both kinds of test, and `regular_interpolates` uses its single
coefficient one on every finite set of samples. This local construction
does not identify a global orbital measure with a product measure.
