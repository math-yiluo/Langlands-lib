# Length and order for nilpotent dual augmentation

`shifted` is the image of an iterate of Verschiebung on primitive
covectors. The surjection `shiftStep` to the next image has kernel the
covectors supported at index zero in that image. Their initial entries
form exactly `lastCoordinates` from `DieudonneCovectorLayers`.
`shiftKernelEntry` is bijective and semilinear for the residue map from
the Witt ring to the field.

A bijective semilinear map over a surjective scalar map preserves length
by the order isomorphism of submodules. Applying this observation to the
kernel and to the quotient by the kernel, then using additivity of length,
gives `length_shifted`. The Witt length equals the sum of the dimensions
of the successive last-coordinate spaces plus the length of the remaining
image.

When the augmentation ideal of the finite dual consists of nilpotents,
`lastCoordinates_bound` makes the remaining image zero for a suitable
iterate. It also bounds the dimension of the coordinate algebra below by
$p$ to the sum of those dimensions. For the upper bound apply
`graphAlgebra_bound` of `DieudonneCovectorGraph` to the inclusion of
primitive covectors. The graph projects onto the coordinate algebra by
`covectorAlgebra_eq_top`. This proves `order_of_dual_nil`.
