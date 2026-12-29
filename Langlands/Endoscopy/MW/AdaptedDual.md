# Dual embedding of a rational twisted Levi

`Langlands.Endoscopy.MW.AdaptedDualStatement` identifies the dual
Levi of a parabolic pair normalized by a rational twisted origin. This
is the dual group part of the standard Levi construction of Mœglin
and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.1, pp. 52 and 54–55. It uses `AdaptedPinning` and takes
additional pinnings of type `GaloisPinningData` for $G$ and $M$.
Each maximal torus and its inclusion in the corresponding group must
be defined over $F$. The chambers and root vectors may be chosen over
the algebraic closure. Both groups have explicit affineness and local finite
type hypotheses.

The integral map `AdaptedPinning.push` on cocharacters is obtained by
transport from the Levi pinning to the common torus and then from the
common torus to the ambient pinning. This map intertwines the star
actions and the coweight maps of the inverse pinned twists. The inverse
convention is the one for the actions on dual groups.

The statement supplies a dominant, star- and inverse-twist-fixed
character $x$ of the original ambient torus with precisely the coroot
zeros described in `AdaptedFaceStatement`. A closed embedding of
$\widehat M$ into $\widehat G$ represents the full dynamic centralizer
of the dual cocharacter defined by $x$. The embedding takes the pinned
torus isomorphically onto the pinned ambient torus. Pullback along
the inverse torus map is `push` in Chevalley character coordinates.
On complex torus points the embedding acts by precomposition with the
inverse of `push`. The asserted compatibility with the actions concerns
the torus and leaves open the inner correction on the whole Levi.
