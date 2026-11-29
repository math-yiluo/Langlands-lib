# Spherical concordance in cyclic product coordinates

`Langlands.BaseChange.cyclicProductSphericalReduction` proves
`Langlands.BaseChange.CyclicProductSphericalReductionStatement`.
Assume the field fundamental lemma for spherical functions. Let a cyclic
algebra over a \(p\)-adic field have coordinates in a product of copies
of an unramified field extension. The generator shifts the coordinates
and applies the generator of the field extension when it wraps to the
last coordinate.

Choose one spherical function in each coordinate. For the upper group
use the product test in these coordinates and the product of the spherical
Haar measures, pulled back through the coordinate isomorphism. For the
lower group use the normalized spherical Haar measure and the image of
the ordered convolution under the field base change homomorphism. These
two tests are concordant.

The lemma `splitFiberConvolution_spherical` identifies fibre integration
of a tensor with the ordered product in the spherical Hecke algebra. It
uses the first-factor convolution recursion and the multiplication formula
for the spherical corner. The field fundamental lemma applies to that
product. `areConcordant_cyclicProduct_of_splitFiberConvolution` then lifts
the field concordance to the product.

The field reduction of concordance of compactly supported tests is
Henniart–Lemaire (2011), I.2.6, printed p. 18. The unramified field
fundamental lemma for all spherical functions is I.6.6, printed p. 47.
The result combines the two with the normalized spherical measures.
