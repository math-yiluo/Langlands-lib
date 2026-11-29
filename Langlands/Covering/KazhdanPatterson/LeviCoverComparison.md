# The block model and the ambient preimage of the Levi

Fix the cover cocycle of the ambient general linear group and the
untwisted cocycles of the blocks. Assume the restriction to each
embedded block is its determinant-twisted cocycle. Assume also that
the commutator of two distinct embedded blocks has coefficient
\(H(\det g,\det h)^{2c+1}\). These are the evaluations of
`blockLeviCocycle` in the same-block and distinct-block cases.

Pull back the ambient cocycle along the block diagonal embedding. The
ratio splitting for a finite product gives a cochain from the block
cocycle to this pulled-back ambient cocycle. With the block embedding
on the base, it gives `leviCoverMapData` and the resulting map on
extensions. The base embedding is injective and the cochain acts on
each fiber by multiplication by a unit. Consequently the image is the
full Levi preimage. `leviCoverEquiv` fixes the central coefficients and
respects the distinguished lifts from each individual block.

Banks, Levy, and Sepanski, *Block-compatible metaplectic cocycles*, §3,
Theorem 11, printed pp. 156–158 (PDF pp. 26–28), give a block formula for
their particular normalized section. This module gives the extension
comparison from the two stated restriction laws. The equality of the
ambient and block cocycles for that choice of section needs the
section calculation of the source.
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
