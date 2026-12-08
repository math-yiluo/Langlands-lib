# Transferring a torus comparison to Borel-induced sections

For each point of the cover, take the normalized torus slice of the
section, apply the torus map, and evaluate it at the identity. When the
torus map commutes with right translations, the slice of the resulting
function is the image of the original slice. This gives its left
transformation law under the new torus subgroup. Conjugation of each
lifted block unipotent subgroup by the torus gives its unipotent left law.
The finite level of the original section passes to the image.

For an equivariant torus isomorphism, assume that the subspaces of the
target torus representation fixed at each specified finite level are
finite-dimensional. Near each point the slices in that representation
share a common finite level. For the forward operator the source slices
lie in the inverse image of the corresponding finite-dimensional space.
For the inverse operator the original slices lie in that space directly.
In both cases the output can therefore be expressed locally by finitely
many evaluations of the original section, which proves continuity and
archimedean smoothness. The slice identity for the two operators makes
their compositions the identity on the induced sections.

The construction implements the pointwise use of the torus comparison
in Kazhdan and Patterson, *Metaplectic forms* (1984), §II.1, pp. 108–109.
