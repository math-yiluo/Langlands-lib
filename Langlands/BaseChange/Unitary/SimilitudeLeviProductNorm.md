# Cyclic norms in similitude Levi block coordinates

For a uniform standard Levi, `linearBlockExtend` and `linearBlockAction` apply scalar extension and the cyclic coefficient action entrywise to a linear block. Block diagonal embedding commutes with both operations, and therefore with the ordered cyclic norm.

`isLeviNormOf_iff_linearBlocks` expresses Levi norm conjugacy as a scalar norm equation on the multiplier and a linear conjugacy equation on each block. Block diagonal conjugating frames in the upper coefficient components assemble into a tuple of linear blocks over the upper coefficient algebra. Conversely, a tuple of blockwise conjugating frames embeds into an ambient frame of the required shape.

`isLeviNormOf_iff_retainedBlocks` reduces the linear conjugacy tests to the leading and middle blocks. Scalar extension of the base element and the ordered norm of the upper element have the same multiplier by the scalar norm equation. Both satisfy the same relation between opposite blocks. The inverse adjoint of the leading block's conjugating frame conjugates the opposite blocks, since their common scalar matrix is central.

The criterion identifies the norm fibres in the block coordinates of local Levi descent. See Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), Lemma 2.12, pp. 267–268, and Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), Proposition 3.7.2, pp. 90–91.
