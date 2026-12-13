# Finite right translations of flat sections

The Iwasawa height increment of right multiplication by an element of the finite cover
takes finitely many values. `exists_flatBorelFamily_finiteRightTranslation` decomposes the
translated flat family by these values. The proof uses
`finite_range_iwasawaHeightIncrement` and `exists_contDiff_interpolation`, as in the
finite equivariance argument for exceptional Eisenstein residues. Each term is the flat
deformation of the right translate of the base vector multiplied by a smooth profile.
The profile is the indicator of one increment on the finite set of actual increments.
The scalar in front of the term is the exponential of the pairing of that increment
with the flat parameter.

`IsKPComplexSectionFactorization.heightProfile_finiteRightTranslate` identifies the complex
factors of each term. The complex lift commutes with the finite cover, since its local components
are the identity at finite places and a finite cover element has central components at complex
places. To compute the Iwasawa height increment, split each norm into its finite and
archimedean norms by the complementary place idempotents. Right multiplication by the finite
element preserves the archimedean norm, which cancels in the logarithmic difference.
Consequently the translation and the profile both act on the finite factor alone.

This allows Corollary II.2.4 of Kazhdan and Patterson, *Metaplectic forms*, §II.2,
pp. 121–122, to be applied term by term when the Eisenstein Whittaker coefficient is
evaluated at a finite cover element.
