# The stable image of principal-level Borel compression

`Langlands.Jacquet.principalLevelBorelStableImage` identifies the stable image of
compression on the fixed vectors at positive principal level with the vectors in
the unnormalized upper-Borel Jacquet module fixed by the intersection of the
level subgroup with the diagonal Levi. The diagonal entries have strictly
increasing multiplicative valuations. The hypothesis on the representation is
finite dimensionality of its fixed space at this level, in addition to smoothness.

The singleton block shape gives the upper Borel and its diagonal Levi.
`principalLevelBorelContraction` specializes `diagonalIwahoriContraction` to this
shape and every positive principal level. Since the diagonal element is central
in the Levi, `compressionJacquetLocalizationEquiv` identifies the
localization of the compressed action with the Jacquet fixed space. Fitting
stabilization yields stationary power ranges and kernels and their complementary
limits. `compressionStableImageLocalization` identifies the same localization
with the stable image and identifies the localization map with the projection
onto that image. On the stable image the projection is the identity, so the two
identifications compose to the restriction of the actual Jacquet quotient.

Casselman's Proposition 4.1.4 and Lemma 4.1.7 give the corresponding image
and compression comparison. W. Casselman, *Introduction to the theory of
admissible representations of p-adic reductive groups*, draft of 1 May 1995,
printed pp. 38–39. Source `casselman-1995-admissible-representations`, SHA-256
`78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`.
