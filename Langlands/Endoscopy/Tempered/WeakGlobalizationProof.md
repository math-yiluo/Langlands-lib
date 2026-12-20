# From the prescribed blocks to the restricted comparison data

`weakGlobalization` proves [`WeakGlobalizationStatement`](WeakGlobalization.md).
The first two conclusions use [assembly](WeakAssemblyProof.md) and
[the finite-place calculations](WeakPlacesProof.md) for the same simple
classes and multiplicities.

## Real decompositions and the family

Suppose the setting has the constructed seed. By the support formula,
every generator has the form `A.entry a`. Its degree is the prescribed
rank, its dual is itself, its sign is the assigned sign and its real parts
are `R.simple v a`. An atom unique to index $a$ therefore isolates that
generator, since any generator containing the same atom must be the entry
of the same index.

In the ordinary case apply this observation to the isolated plane of a
higher rank block. For a line use its marked place, where it is exactly
the sign line and every other generator avoids that atom. In the unitary
case positive rank gives an atom at every place and the unitary profile
makes it an isolated angular character. All these places belong to the
auxiliary set. Together with the field condition, smaller ranks and the
absence of repetitions within a simple profile this proves `Prescription`.
[The family theorem](WeakFamilyProof.md) now applies with the stipulated
image rules and multiplicity coordinates.

## Component groups and packets

The shared sign presentations give the two isomorphisms. The
[component comparison](WeakComponentsProof.md) supplies compatible
localization and Levi coordinates for each of the three patterns.

Restrict the parent set of each real atom to active indices. For an active
parent an isolated atom gives a singleton row, so higher rank ordinary
blocks and all unitary blocks have such a row at every base place.
An ordinary rank-one block has a singleton row at its own marked place.
For two active parents, if either has singleton rows everywhere, take a
place with a singleton row for the other. For two ordinary rank-one
parents, use the place marked for that pair. Its sign line gives exactly
the two-element row. This proves the required pair condition since a
nonzero scalar coordinate implies activity.

The row equations, separation and copies of labels in `Packets` now
complete the data for [packet coverage](WeakPacketProof.md). Apply it on
the Levi in either series and on the ambient group for the unitary case.
The argument needs the stated simultaneous local prescriptions on the
simple globalizations, including the additional pair markings in the
ordinary case. It does not construct these arithmetic inputs.
