# The parabolic direction and the two Galois actions

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
p. 148, places the correction of the Galois action in the Levi of the
barred parabolic and compares the pinned action of the barred endoscopic
group with that of the ambient group on the covering torus.
`DiagramParabolicDirection.position` gives the lattice argument for
these properties in the presence of `DiagramLieData`.

The input fixes the ambient pinned cover, its identification with the
diagram lattice, and a dominant cocharacter $\nu$. The barred endoscopic
roots vanish on it. Its image in the quotient torus is fixed under the
original endoscopic pinned action. The condition on the images of the
barred coroots follows from `DiagramRootCover` and `DiagramFolding` by
`coroot_of_folding`, using the second coroot formula.

## Comparing the actions

`compare` lifts the ambient Weyl correction through the cover. The
identification $W$ from the barred endoscopic cocharacter lattice to
the covering lattice matches root evaluations and coroots. Thus each
endoscopic reflection acts through an ambient reflection, and induction
on products gives a lift of the endoscopic Weyl correction. Write $u$
and $r$ for the ambient and endoscopic corrections on the common lattice.
The transport equalities in the original torus and injectivity of the
cover on cocharacters give
$$
(r^{-1}u\,\sigma_v)_* W = W (\sigma_h)_* .
$$
Here $*$ denotes the action on cocharacters implemented by
`coweightEquiv.symm`, and $\sigma_v,\sigma_h$ are the pinned actions.

`endoscopic_fixed` shows that $\sigma_h$ fixes $W^{-1}\nu$. This
cocharacter and its image in the quotient are central in their respective
groups by the vanishing conditions and `pi_g_mem_central`. In the
quotient, rationality and centrality remove the pinned action and the
Weyl correction. Injectivity of the projection on the fixed lattice
from `diagramTorus` then gives invariance under the corrected endoscopic
action. Centrality removes its Weyl correction as well.

Consequently the corrected ambient action fixes $\nu$. The lemma `walls`
compares two dominant functionals related by a Weyl element. It shortens
a word by deletion if the prefix sends the last simple root to a negative
root. Otherwise dominance forces the last simple root to have value zero
for the second functional, so its reflection can be removed. Induction
gives equality of the functionals and membership in the subgroup generated
by reflections in their zero walls. Applying this to $\nu$ and its pinned
translate proves that the pinned action fixes $\nu$ and that $r^{-1}u$
acts through the Levi Weyl group. Transposing the comparison through the
perfect pairings gives the character identity in `DiagramLeviPosition`.
