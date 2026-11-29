# Nonnegative ordinary tests in regular concordant pairs

`PositiveRegularConcordanceStatement` starts with a regular
semisimple norm for a cyclic algebra over a characteristic-zero
nonarchimedean local field, and with Haar measures on both general
linear groups. It gives a concordant pair of regular Schwartz–Bruhat
tests with ordinary support in a supplied neighborhood of the norm.
The ordinary test is real and nonnegative, is one at the norm, and has
positive orbital integral for every compatible ordinary measure pair.

The proof first intersects the neighborhood with the open regular
norm locus and uses `regularConcordanceCalibration` there. It replaces
the ordinary test by its pointwise absolute value. This preserves
local constancy, compact support, the support set, and the value one
at the chosen element. Since the support lies in the norm locus,
`vanishesOffNorms_of_isNorm_support` gives the required vanishing.
Reverse regular transfer supplies a new matching twisted test. The
last claim is `orbitalIntegralPositivity` for the nonnegative ordinary
test. This construction does not assert that taking absolute values of
both tests in an original concordant pair preserves concordance.
