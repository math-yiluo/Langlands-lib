# A pinned matching with common covers

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
p. 148 and §5.4, pp. 153–155, uses a parabolic in the centralizer and
a common family of representatives for the different twists.
`PinnedLevi.Target.Covered` puts the matching, its individual covering
maps and a single refinement of the representatives in the same pinned
coordinates. It retains the equalities with the projection, lattice map
and index of the prescribed parabolic lift.

`exists_covered` assumes the Levi realization, matching construction,
coordinate and class statements. The other inputs include the group
bound, row and pinning conditions, the regular fibre with its integral
representative, and the unramified diagram. The original centralizer
root identifications with their lattice and Galois compatibilities are
required for each base at that diagram. The original Borel, parabolic
lift, chambers, quasi-split hypotheses, reference identifications and
regularity are also explicit.

The proof uses the pinned decomposition for the topology and the unit
position. `Target.exists_base` and `Base.direction` provide the original
centralizer point and direction before any matching is chosen. For each
matching, `Target.ambient` applied to its row realization supplies the
ambient twist needed by `CommonTwists.exists_matching_covers`. Finally
`CommonTwists.exists_refined` selects one refinement for the whole
family. The construction does not use an identity of orbital integrals.
