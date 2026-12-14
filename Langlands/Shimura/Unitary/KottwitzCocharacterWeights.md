# Evaluating weights on the geometric diagonal

This module gives two consequences of the normalized Satake convention for the regular comparison of Clozel (1990, §6.1). The coefficient calculation adapts `KottwitzSatakeCoefficients` to `UnramifiedExtensionDatum.SphericalBaseChange` of arbitrary degree.

* `exponent_pushforward` groups rational Hecke coefficients according to their Iwasawa exponents. Since `twoRhoPairing_normCochar` multiplies the pairing by the degree, the two nonzero normalizing factors agree at every image exponent and cancel. `sum_weight` evaluates the resulting equality against any complex function of a cocharacter.
* `norm_coordinates` computes the geometric matrix of the ordered norm of a diagonal cocharacter point. Arithmetic Frobenius on the coefficient field becomes inverse geometric Frobenius in the closure. The Galois action on chart coordinates thus relates successive twists to successive Frobenius labels. Powers of the rational prime are fixed, so the diagonal entries multiply by adding the labelled exponents. Their sums are the exponents of the norm cocharacter.

`cocharacterWeight` uses the geometric diagonal to evaluate any function on extension points, assigning zero when there is no such point. For positive rank the matrix coordinates determine the point. The two evaluation lemmas identify the values at a realized base cocharacter and at the norm of a realized extension cocharacter with the function on the extended base point and on the ordered norm, respectively.
