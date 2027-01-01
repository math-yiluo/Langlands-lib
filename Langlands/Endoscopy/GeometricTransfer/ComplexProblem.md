# Localized transfer for one complex matching problem

Mœglin–Waldspurger, vol. 1, I.5.7, pp. 134–135, consider the transpose from
stable distributions supported over the target classes corresponding to a
stable semisimple source class. This module constructs that map for a single
smooth problem over an algebraically closed `RCLike` field. The test transfer
uses the hypotheses of `SmoothProblem.Data`, including existence of matches,
neutral source measures, density of the norm rows and continuity of the stable
orbital values on regular indices. The assertions here concern support,
localization and duality for this map. They do not include surjectivity or
the kernel description of the sum in I.5.7.

For a semisimple source point $s$, `corresponding U s` consists of all
semisimple target points related to $s$ by `U.N.Related`.
`corresponding_iff` shows that this is equivalent to requiring correspondence
with some point in `stableClassInChart X.α s`. It uses the rational identity
conjugator for one direction and geometric invariance of the norm relation
for the other. This equivalence by itself needs no algebraic closedness.

`complexParameters` uses `GeometricNorm.exists_parameters` once for all
semisimple source points. The finite rational orbit covers come from
`geometricRepresentatives`. The base change of each semisimple point has
closed orbit by `TwistedTrace.Coordinates.closed`. Over an algebraically
closed field `stable_chart_iff_of_isAlgClosed` therefore converts the source
condition and target class comparison into the criterion (st1), including
singular points. The resulting `StableParameters` gives `finite_corresponding`
by taking representatives for the finite set of realized target values in the
norm fiber. The formula admits an empty set of representatives.

`Data.complex_kernel` applies `Parameters.transfer_kernel` to the singleton
source value and these target values, then rewrites the preimages using
the two Jordan parameter identities. The resulting `complexLocal` acts on
the quotients by the closed local kernels of `ArchLocalization`.
`complexTransfer` uses `Parameters.ClassFiber.transferGeom`, with dual Haar
lines for the source and the group downstairs on the target. Its pairing
with measured tests follows from `ClassFiber.pairing`. In Haar coordinates
`complexTransfer_local` identifies the transferred functional with the
pullback of the transpose of `complexLocal` along source localization.
