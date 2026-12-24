# Normalizing the quotient in a change of flags

The Weyl integrals used in AGIKMS, Theorem 6.5.1, involve choices of measure. This internal construction distinguishes the reference measure supplied by a common compact subgroup from the normalization of an individual integral. It applies to the two radicals after pulling the target back to the source Levi.

Let $A,B$ be closed subgroups of a locally compact Hausdorff group and $K$ a compact open subgroup of the ambient group. Assume that every element of each of $A,B$ lies in a compact open subgroup of that group. Put $H=A\cap B$, viewed inside $B$. The reference measures on $B$ and $H$ give mass one to their respective intersections with $K$. The compact open covers yield right invariance and `sourceQuotientMeasure` gives the associated measure on $H\backslash B$.

The image of $B\cap K$ has measure one. Indeed, `measureReal_compactOpenQuotientOrbit` expresses its real volume as the quotient of the two masses above. Compactness makes this volume finite. `flagVolume` scales the quotient measure by a prescribed nonnegative real $c$. The image then has mass $c$, and for $c>0$ the measure is positive on nonempty open sets and compatible with the measure on $B$ scaled by $c$ and the unchanged measure on $H$. Local finiteness also holds for $c=0$.

`eq_flagVolume` identifies a nonzero regular right-invariant measure from its mass on this image. Uniqueness up to a positive scalar on the left quotient first gives a multiple of the reference measure. Evaluation on the image fixes the scalar. In particular, using self-dual coordinates requires verifying invariance and determining this one mass in those coordinates.

`FlagCompact.radical_cover` obtains the required cover for either geometric radical. Its point group agrees with the dynamic unipotent group for the split component cocharacter, and contraction puts every singleton in a compact open subgroup. The statement allows equality with the radical image, as required for a pulled-back target.
