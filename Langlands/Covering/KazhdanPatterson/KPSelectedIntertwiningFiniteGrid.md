# Finite grids in the selected-place intertwining integral

`KPSelectedIntertwiningFiniteGridStatement` assumes a factorization of a section
into a selected factor and factors at the omitted places. The omitted factors
take the value one at the identity. Given a finite-grid interpolation of the
selected factor in its finite-place arguments, the statement expands the
selected local intertwining integrand as a finite sum. Each summand is the
product of a joint archimedean kernel and one local intertwining kernel at each
selected finite place.

The archimedean kernel evaluates the original section on the archimedean
intertwining argument multiplied on the right by the tuple of grid entries,
extended by identities elsewhere. Only the archimedean argument contributes to
that kernel's height. Each finite-place kernel includes the height at its own
place and evaluates the corresponding interpolation function there.

`kpSelectedIntertwiningFiniteGrid` derives the identity from the local
coordinates of `kpSelectedIntertwiningLocalIntegrand`. Evaluating an inserted
adele at a selected place identifies the unipotent lift in the local inversion
coordinates. The proof splits the height using
`borelIwasawaHeightCharacter_projection_coverMap_eq_mul` and restricts the
remaining finite product to the selected finite places. It identifies each grid
coefficient using the section factorization, since all its omitted arguments
are identities. Applying the assumed interpolation and distributing the
height through the sum gives the expansion.
