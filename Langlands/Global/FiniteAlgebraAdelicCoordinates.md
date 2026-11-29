# Finite adelic units in scalar-extension coordinates

A basis of a finite-dimensional algebra extends to a basis over each
completion and over the finite adeles. `ofCoordinates` assembles a family
of local tensors into a finite-adelic tensor if every coordinate is integral
at almost all finite places. Coordinate evaluation recovers every local
tensor and detects equality. `unitsOfCoordinates` applies this construction
to the units and to their inverses. Evaluation detects the two inverse
identities. Conversely, the values and inverses of an actual finite adelic
point have integral coordinates at almost all places.

For local levels with uniformly integral coordinates almost everywhere,
`isUniformlyIntegral_of_coordinates` proves the corresponding uniform
integrality for each regular function. Were a regular function to admit
nonintegral values on the levels at infinitely many places, choose a local
witness at each such place and the identity elsewhere. The chosen family
and its inverse have integral coordinates almost everywhere and determine
a finite adelic point. Evaluating the regular function there gives a finite
adele, whose coordinates are integral at almost all places.
