# Flat deformation at complex places in rank two

This local calculation for Kazhdan–Patterson, *Metaplectic forms*, §II.3 compares the adelic deformation with the change of parameter in a complex flat family. The field is totally complex.

For a decomposition $d u \kappa$ with diagonal $d$, upper unipotent $u$ and unitary $\kappa$, `borelIwasawaHeightCharacter_complex_rankTwo` computes the height of the one-place inclusion along the rank-two root direction as
$$
(\lVert d_0/d_1\rVert^2)^{z/2}.
$$
The inclusion sends the unitary factor into the standard compact and preserves the upper unipotent and diagonal factors. The full idele norm of each diagonal entry is the square of its complex norm, giving the formula by subtraction of real logarithms.

`kpGenuineExtension_rankTwo_eq_height_mul` expresses an arbitrary element of the local cover as a central element times a split matrix. In the Iwasawa decomposition of that matrix the family has parameter-independent restriction to the unitary factor. Its change on the diagonal is exactly the height computed above, and the central character is unchanged. Thus the genuine extension at the shifted parameter is the initial extension multiplied by the local height.
