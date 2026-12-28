# Regular ordinary rows in toral coordinates

Let \(H\) be the endoscopic group and \(S\) the quasi-split group in
`OrdinaryContext`. Write \(\ell\) for the given isomorphism on
cocharacters of their pinned tori. For a toral point \(Y\) of \(H\),
`ambientCoordinates` is the toral point \(Y\circ\ell^*\) of \(S\).
The pullback \(\ell^*\) is defined using the perfect pairings in
`RootDatumTranspose`.

`mem_rows_iff` expresses the geometric regularity test in `Rows` using
only toral points. A rational \(y\) belongs to the row set if and only
if it lies in `stableToralClass` for some \(Y\) whose ambient coordinates
are regular. In one direction, take the coefficients of the dual number
values of characters on the tangent vector in `Rows`. In the other,
realize \(\ell\) by a split torus isomorphism using
`DiagramUnramifiedSplittingProof.exists_iso_of_cocharacterEquiv`.
For any such isomorphism the lattice pairing identifies pullback of
characters with \(\ell^*\), and `Lie.characterValue_comp` then computes
the transported tangent vector.

`toralTargets` is the rational locus in \(S\) obtained by taking all
such \(Y\) and their ambient toral classes. Assume `CarriesRoots`, so
every endoscopic root is an ambient root pulled back by \(\ell^*\),
with corresponding coroot. Then regularity on the ambient side implies
regularity on \(H\). `exists_weyl_transpose` intertwines the action of
each endoscopic Weyl element with an ambient Weyl element, which proves
`ambientCoordinates_orbit`.

`exists_row_coordinates` applies the geometric conjugacy, Weyl orbit
and Galois descent results of `StableToralClassProof`. One choice of
\(Y\) gives a Galois-fixed endoscopic orbit, the entire stable class
of \(y\), and the same ambient toral locus for every stable conjugate
of \(y\). This computation uses geometric conjugation. Identifying
`toralTargets` with the rational image relation defined by admissible
diagrams requires a further argument.
