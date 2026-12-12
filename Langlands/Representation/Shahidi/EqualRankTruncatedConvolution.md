# Fourier integral of a truncated convolution

`truncatedAdditiveConvolution` restricts the integration variable of a convolution to a measurable additive subgroup. On that subgroup, the difference of the two convolution variables belongs to the subgroup as well.

The inverse character of the outer variable splits into the product of the two inverse characters of the convolution variables. Extending the character-weighted inputs by zero gives an ordinary integrable convolution supported on the subgroup. Its integral is the product of the two character-weighted integrals by `MeasureTheory.integral_convolution`. This is the finite-truncation identity used after translating the lower coordinate in the equal-rank intertwining integral.
