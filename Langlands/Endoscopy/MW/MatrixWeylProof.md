# Transporting normalizer actions through the integral norm

`matrixWeyl` proves `MatrixWeylStatement`. Expressing the endoscopic
element in the coordinates of `MatrixNorm` shows that its torus factor
acts trivially on the aligned ambient torus. The remaining factor gives
the prescribed inverse pinned twist. The centralizer identity in the same
coordinates then allows `matrixNormalizer` to be applied to any lift whose
action on the smaller torus comes from a root datum automorphism.

To pass from the matrix calculation to the lattice, express both torus
embeddings on complex points. `AlignedNorm.represents` and the point
formula in `dualNorm` identify the smaller one with the composite of the
larger one and the inclusion $j$. Injectivity of the ambient embedding
therefore gives the intertwining square on complex points. These points
determine the morphisms since the source torus is smooth and the target
is separated over $\mathbb C$. Apply the square to cocharacters, using
`dualTorusAction` to compute both vertical maps and `AlignedNorm.push`
to identify the horizontal map with $f$.

For a reflection, take its representative in the connected endoscopic
dual from the normalizer description and apply the calculation over the
identity of the Weil group. For a Weil element, the implementing matrix
restricts to the pinned action by `dualPointAction_section`. Finally both
pinned actions have open kernel. For each Galois element the translate of
the intersection of the two open subgroups meets the dense image, giving
a single Weil element with both prescribed actions.
