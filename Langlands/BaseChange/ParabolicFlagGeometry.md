# The flag space of a standard parabolic

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 7–8 (printed pp. 872–873), uses
finite parabolic counts expressed through invariant flags. The flag
space attached to an ordered block shape consists of the flags of
the same dimensions as the standard coordinate prefixes.

`parabolicFlagGeometry` proves that the general linear group acts
transitively on this space and that the stabilizer of the coordinate
flag is the specified upper block parabolic. The transitive action
uses the linear equivalence matching two flags. The stabilizer is
identified by the vanishing of the entries below the block diagonal.
`parabolicFlagRankStep` computes each dimension increment by
counting the coordinates available before and after the corresponding
block is included.
