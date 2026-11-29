# Cuspidal calibration at a split finite place

Let \(F\) be a characteristic-zero nonarchimedean local field and let the
split cyclic algebra be \(F^{m+1}\). `splitCuspidalCalibration` constructs
Schwartz–Bruhat functions on \(\mathrm{GL}_{r+1}(F)\) and
\(\mathrm{GL}_{r+1}(F^{m+1})\), both compactly supported on their full groups.
The ordinary match for the split tensor is its ordered convolution with
respect to the supplied Haar measure on \(\mathrm{GL}_{r+1}(F)\).

The proof puts the affine-generic selection test in the first coordinate
and normalized indicators of a compact open fixing subgroup in the other
coordinates. The indicators are convolution idempotents, and right
invariance makes the ordered convolution equal to the first factor.
The split matching theorem gives concordance for product Haar measure.

The selection test has vanishing constant terms. Its open set is the locus
in the pro-unipotent Iwahori with a fixed nonzero cyclic residue product.
Every point there is regular elliptic and the test has value one there.
The orbital integral is nonzero for every quotient measure compatible
with the supplied ambient Haar measure and a right Haar measure on the
centralizer.

Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ en
caractéristique non nulle*, I.6.7–I.6.8, motivate this compactly supported
analogue of the split auxiliary-place construction. Their construction
uses cuspidal matrix coefficients with prescribed central character and
convolution on the quotient by the center. The local analogue uses the
affine-generic construction of
`Langlands.Representation.AffineGeneric.SelectionTest`.
