# Discriminants on rational faces

For a toral parameter \(Z\), `ToralPoint.productOn Z R` multiplies the
values \(Z(\alpha_i)\) over a set \(R\) of absolute roots. In an ordinary
chart for \(Z\), `LocalLieFamily.OrdinaryChart.face_discriminant` identifies
the image in the separable closure of the Lie discriminant at every
`facePoint` with this product for the zero roots of the face direction.
The direction may be any rational cocharacter of the common torus whose
zero roots contain the original Levi roots.

This is a coordinate version of the discriminant computation in
Halleck-Dubé, Lemma 16.22, pp. 161–162. It separates the calculation over
the splitting field from the valuation assumptions on the roots.

`GeometricLie.discriminant_of_root_range` first works with a split maximal
torus and any injective enumeration of its roots. Differentiating the
adjoint action gives the root value on each weight line and zero on the
zero weight space. The internal weight decomposition, `splitRootLieLine`
and `detModuloKernel_of_lines` then compute the determinant modulo the
kernel. For the face, the common torus maps through the original Levi,
and `dynamicCentralizerRoots` identifies precisely the roots with zero
pairing. The conjugator in the ordinary chart transports the rational
endpoint to its toral tangent in this Levi. Invariance under conjugation
and compatibility with scalar extension give the formula over the
separable closure.
