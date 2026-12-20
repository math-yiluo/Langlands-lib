# From the affine classification to a universal framed line

`AffineComparison` packages the properties of a group scheme and framed
lines needed for `NormalizationKernel.Representation`. On affine tests
a relation is total in both directions, identifies equality of points
with isomorphism of lines, and respects pullback and multiplication.
Injectivity on functions is assumed on all tests.

When the group scheme is affine, a framed line corresponding to its
identity morphism gives the universal family. For a framed line on any
parameter scheme, pull back to all affine tests and take the associated
points. `value_comp` and the comparison make them natural, so `extend_tests`
gives a unique parameter map. The required isomorphism of lines can be
checked on all affine tests by `iso_of_tests`. Conversely an isomorphism
forces the parameter map to have exactly these restrictions. For products
the same detection argument applies, now using the multiplication law on
affine tests and `pull_tensor`. Finally `NormalizationUnits.thin` gives
uniqueness of morphisms of framed lines.
