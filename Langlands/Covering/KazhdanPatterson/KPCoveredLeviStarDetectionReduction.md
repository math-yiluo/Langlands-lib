# Detecting genuine Levi modules on blockwise star lifts

`kpCoveredLeviStarDetection_of_localIntegrability` proves
`KPCoveredLeviStarDetectionReductionStatement`. It assumes the character theorem
`KPCharacterLocalIntegrabilityStatement` on the individual full covers.

Fix the family of covers and a nonempty block shape `B`. Since the number of
blocks is at most the ambient rank, that rank is positive. Thus
`kpHilbertFamilyBlockMapData` supplies the comparison of the block cocycle
with the ambient cocycle on the Levi. Each block also has positive size, so
`ProductDetection.densities` applies the hypothesis in that rank with the
specified coefficient map and splitting data. It gives the character densities
on the full block covers with local values on the conull regular locus.

`ProductDetection.exists_levi_value` combines this comparison and these
densities. For the given nonzero finite-length smooth genuine module it yields
admissibility and a tuple whose block powers are regular semisimple. Every
lift of the embedded tuple of powers has a nonzero local character value.
The projection of `kpLeviStar` is this embedded tuple by definition. Applying
the result to that particular lift gives the required value and its local
character identity.
