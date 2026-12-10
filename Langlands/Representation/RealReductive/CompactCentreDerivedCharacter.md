# Regular character of the derived restriction

`derivedCharacterAverage` integrates the ambient regular character along the connected centre with the inverse of its scalar character as weight. The integration uses Haar probability measure on the torus. At a regular point of the derived slice, multiplication by a torus element preserves regularity. Scalar covariance of the ambient character cancels the inverse scalar in the average, giving the ambient character value at the image of the point.

`isRegularCharacterFunction_restrict` uses the Haar normalization that pushes the product of derived and torus measures to the ambient measure. It tests the derived action against a smooth compactly supported function. On the product group, the test is the derived test times the inverse torus character. Averaging this product test over the finite central kernel gives a smooth compactly supported test that descends to the ambient group. Haar invariance makes the kernel average preserve the integral against any function pulled back from the ambient group.

The descended test therefore has the same integrated operator as the original product test. The torus character and its inverse cancel in the action, so Fubini identifies this operator with the integrated derived operator. Applying the ambient trace identity to the descended test and using Fubini on the character integral gives the trace against `derivedCharacterAverage`. Local integrability of the pulled-back ambient character gives integrability on the support of the product test.

This character transfer implements the restriction to the derived group in Borel–Wallach (2000), proof of II.5.4, printed pp. 40–41, using the product measure and the finite central cover.
