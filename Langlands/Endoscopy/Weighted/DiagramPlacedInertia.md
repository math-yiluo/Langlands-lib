# Inertia of the induced group in the coordinates of an inner diagram

This gives a way of using the ramified criterion of `DiagramInducedInertia`
for the induced barred group selected by a lift and a barred Levi. It is an
internal consequence of the root and lattice comparison for the ramified
case of Waldspurger §5.4, p. 155.

For `I : DiagramInnerData X p`, the data `I.Placed Y L q` identify the
ambient cocharacter lattice and three root pairings. The pairings are those
of the ambient group `g`, its cover `p` and the barred group `h`. The
last group corresponds to the group induced from the projection of `q`
in the row `L` of `Y`. The comparison respects the two lattice inclusions
and the placement of the last group. Its star action is compared through a
homomorphism from the Galois group to the acting group. In particular,
inertia may have nontrivial image.

`Placed.covers` uses surjectivity of `I.ambient` and the identification
of the image lattice with the coroot lattice. `coroot_of_surjective`
yields the coroot identity for the full map, then the root pairing
equivalences give a preimage of every ambient coroot. `coordinates` uses
this and changes from the lattice of `p` back to the original one by
`I.inner`. No choice of a Levi face enters this construction.

The equivalence `star_eq_one` follows on the full cocharacter lattices by
injectivity of the coweight representation. Thus `ramified_iff` converts
nontriviality of the induced action on the image of absolute inertia to
nontriviality for the actual pinning. Given a forward elliptic face, a
finite shift and a pinned chart on its class, `criterion` uses equality
of the chart parameter with the chosen lift modulo the fixed ambient
centre. `BarredCoordinates.liftAt` supplies the representative needed for
`neutralRoots`. Together these facts prove `transformation` by applying
`ramified_of_neutral` with the given integral model and face. It gives the
nontrivial compact character, transformation and cancellation criterion
on the stable toral class of the original match. The placement and the
pinned chart are hypotheses of this result.
