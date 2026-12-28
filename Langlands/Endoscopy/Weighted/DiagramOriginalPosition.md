# The action of the original pinned twist on the torus

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.1–5.2, pp. 147–148, uses a Borel pair in the centralizer coming from the original pair, with the original Borel contained in the given parabolic. `DiagramOriginalPosition` records the original geometric pinning, its torus identification, this containment and a pinned automorphism inducing the given twist. Existence of such a position is an input.

The module derives the lattice data used in the centralizer construction. For `exists_action`, the root datum comparison pulls back characters. Its inverse gives the forward permutation of roots. The coroot formula identifies that permutation with the one of the pinned isomorphism, so it preserves the base. The inverse of the resulting coweight equivalence acts on cocharacters by composition with the torus automorphism.

`torus_action` uses the Levi intertwining equation and the restriction of the twist to the reference torus. After composing with the torus inclusion the square follows from those two equations and the pinning square. Cancellation and inversion of the chart give the formula in reference coordinates. `original` and `lift` thus construct both `DiagramOriginalPinning` and its compatible `Lift` from the same geometric data.
