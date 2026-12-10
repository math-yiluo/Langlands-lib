# Vanishing of cohomology near closed sets

`CohomologyClassVanishesNear` says that a class on an open neighborhood
vanishes on restriction to some smaller neighborhood.
`CohomologyVanishesNear` asserts this for all classes on all open
neighborhoods in the indicated degree. Cohomology is computed by the
section complexes of a chosen injective resolution. In positive degrees
this neighborhood vanishing holds at a single point by local exactness
of the resolution.

The proof of the union criterion uses naturality of the Mayer–Vietoris
connecting map under restriction. Once a fixed class vanishes on a neighborhood
of each piece, its restriction to the union of those neighborhoods comes
from a class on their intersection. If that class splits into a difference
of restrictions after shrinking the neighborhoods, its image under the
connecting map vanishes. In degree zero, the splitting can be given on
sections of the original sheaf because the identification with
degree-zero cohomology commutes with restriction.

For two closed subsets of a normal space, any neighborhood of their
intersection contains an intersection of open neighborhoods of the two
subsets. Thus vanishing near the intersection in the previous degree
supplies the splitting with both terms zero.

For a compact set sliced by a continuous real function, an open
neighborhood of a level set contains all slices in a sufficiently small
interval about that level. For a fixed class that vanishes near each level,
this gives vanishing near each of those small intervals. The interval
gluing lemma combines adjacent intervals using their splitting assumption.
Vanishing in the previous degree near each level supplies the splitting,
since adjacent closed intervals meet at a singleton. This is the
cohomological gluing used when cutting compact boxes across a coordinate
slice in Cartan's proof, Exposé 19, §2.
