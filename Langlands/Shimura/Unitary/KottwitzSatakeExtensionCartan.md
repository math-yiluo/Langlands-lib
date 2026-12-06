# Cartan diagonalization over the embedded extension field

`extension_hasGeometricDiagonalization` gives geometric diagonal
representatives of the integral level double cosets. It applies to a
chart of positive matrix size with \(A\) finite-dimensional over
\(\mathbb Q\), over a field \(S\) embedded in \(\overline{\mathbb Q}_p\)
as a \(\mathbb Q_p\)-algebra with compatible rational scalars.

For a complex embedding of \(K\), the compatible integral diagonalizers
are constructed over its stabilizer fixed field by
`exists_compatible_label_diagonalizers`. Transport each factor on the
label orbit by the automorphisms fixing the embedded field. Stabilizer
invariance makes the transport independent of the chosen automorphism.
On the conjugate orbit, use inverse transpose with both indices reversed.
If the orbits coincide, compatibility at the original label gives the
same inverse-transpose relation throughout the orbit. On every other
label, use the identity. Coefficient automorphisms preserve integrality
of the entries of each factor and its inverse.

The resulting tuples are equivariant and satisfy the isometry relation.
`exists_integralPoint_of_isGaloisEquivariant` descends both factors to
elements of the integral level, giving a diagonal matrix at the original
label. Diagonality at a label is transported throughout its orbit by the
equivariance of the chart coordinates. It also passes to the conjugate
label because the similitude identity expresses the antidiagonal
transpose there as the scalar multiplier times the inverse at the
original label.

Induct over the finite set of labels. When the next label needs
diagonalization, its orbit and conjugate orbit contain none of the labels
already diagonal. The constructed factors preserve those earlier
matrices because their coordinates there are identities.

`extensionCartanDatum` applies this result to a Frobenius extension at a
prime unramified in \(K\). With Iwasawa exponents for that integral level,
`extensionGeometricCartanDatum` gives Cartan representatives on the
dominant fixed cocharacters, as used in the triangular argument of Cartier,
*Representations of \(p\)-adic groups: a survey*, Corvallis Part I (1979),
§4.2.
