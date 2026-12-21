# Forward matching near a regular parameter

This is a sufficient local criterion for the [single transfer equations](SingleTransfer.md)
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.2.4, pp. 34–35. It uses the regular matching rows with the full
stabilizer normalization and the stable sums on the auxiliary extension.

A `LocalMatching.Branch` through a parameter $a$ chooses auxiliary
regular points depending continuously at $a$ on the parameter. Its
rational source representatives can be enumerated locally by those
at $a$. Along each such choice the extended transfer factor and, for
each source test, the normalized full-centralizer orbital integral
must be locally constant at $a$. Neither the enumeration nor the
neighborhood of constancy is required to be global. The transversal
used here may differ from the consistent one used in `LocalMatching.rows`.

`BranchData` records the auxiliary points, enumeration, and factor
condition. On a locally compact parameter space `BranchData.ofFullTrack`
supplies the orbital condition from a [proper family](FullTrack.md) for
each source representative. This uses joint properness, a locally fixed
full centralizer with measure, and continuity and nonvanishing of the
moving determinant at the center. The general criterion below also applies
when local constancy follows by other means.

`Parameters.RegularCover` takes finitely many branches. Repeated stable
classes, central translates and collisions of projected orbits are
allowed at the center. Every row over
a nearby parameter must be geometrically conjugate to a central translate
of a branch at that parameter. These hypotheses on the sections and
orbital behavior are inputs to the criterion.

`Branch.formula` uses `MatchingCovarianceStatement` with central element
one to change transversals. `MatchingSumStatement` converts to the sum
of full-stabilizer integrals multiplied by the transfer factors and the
common twist scalar. Reindexing by the local enumeration and intersecting
finitely many neighborhoods gives `Branch.constant`. `finite_matches`
uses matching covariance to check the central character law on any
finite set of rows. [Finite stable interpolation](StableRange.md) then
produces one test with all the prescribed matching values. In
`RegularCover.solve` this applies to the center rows. The test's orbital
values along the branches stay constant near the center by
`StableLocalStatement` and continuity. On a common neighborhood
`LocalMatching.transport` uses stable covariance and matching covariance
with the same inverse central character to handle every covered row.
This proves the local solution required at that parameter. It does not
assume prior existence of the single transfer.

## Compact representatives

`Parameters.CompactCover` gives a second local criterion when $T$ is
Hausdorff. Near $a$ suppose all rows can be represented, up to change
of lift and stable conjugacy, by points indexed by a compact space $W$.
Their parameter map $\pi:W\to T$ is continuous and the representatives
can be chosen over the same parameter. Over $a$ only finitely many
classes modulo central translation may occur. Require branch data for
the family at each point of this fiber. The index space need not map
injectively to the parameter space.

`CompactCover.solve` prescribes the finitely many center values using
`finite_matches` and extends the equality to the entire fiber by
`transport`. The interior of the set of agreement in $W$ contains the
fiber by `Branch.constant` and local constancy of the stable sum. Its
complement has compact and hence closed image under $\pi$. Removing
that image leaves a neighborhood of $a$ where the one test works for
the whole family, and `transport` gives agreement on every covered row.
