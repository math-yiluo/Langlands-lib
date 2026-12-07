# Compact-finite vectors of the Banach complex standard module

`compactFiniteEquiv` identifies the compact-finite complex principal series
with all unitary-finite vectors in the derivative carrier of the compact
Banach representation. `isSmoothGKIntertwiner_compactFiniteEquiv` gives the
intertwining identities for the unitary action and each real matrix
direction. `ComplexStandardCompactFiniteStatement` packages the existence of
this equivalence with those identities.

Transport `smoothEquiv` to the derivative carrier. The inverse followed by
inclusion into the space of scalar functions is an injective unitary
intertwiner for right translation. The orbit spans on the two sides thus
have equivalent finite dimensionality, using the image of the unitary
matrix group in the general linear group for the scalar action. This
restricts the smooth equivalence to the two compact-finite submodules. The
intertwining identities are inherited from right translation and the chain
rule computation for the Banach Lie derivative in
`ComplexStandardCompactSmoothVectors`.
