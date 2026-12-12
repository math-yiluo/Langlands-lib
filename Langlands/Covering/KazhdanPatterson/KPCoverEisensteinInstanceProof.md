# Bernstein–Lapid for compact-finite Kazhdan–Patterson sections

`kpCoverEisensteinInstance` proves `KPCoverEisensteinInstanceStatement.{u}`
for the Borel sections finite under the archimedean compact subgroup. It
applies `kpCoverEisensteinInstanceReduction` to `coverEisensteinTheorem`
at universes `.{u, u}`. The reduction specializes the covering theorem to
the standard Borel of the Kazhdan–Patterson cover and transports its
Eisenstein series and intertwining operators through the diagonal chart.
This gives meromorphic continuation of both families, the functional
equation, and the root-hyperplane bounds in the Kazhdan–Patterson
parameters.

`kpCoverSmoothSections_of_smoothTorus` applies
`kpCoverSmoothSectionsTorusReduction` to this compact-finite theorem.
Its sole hypothesis `KPCoverSmoothTorusStatement.{u}` is the smooth
split-torus theorem `CoverSmoothTorusFor` at the Kazhdan–Patterson
covering. The conclusion is `KPCoverSmoothSectionsStatement.{u}` for
all smooth Borel sections of finite level.

The covering theorem follows Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, Theorem 2.3 (1), (3), (4) and (6)
and the corollary at the end of §8.6. For the covering, sections,
and integrals used in the specialization see Kazhdan–Patterson,
*Metaplectic forms*, §II.1, pp. 107–111.
