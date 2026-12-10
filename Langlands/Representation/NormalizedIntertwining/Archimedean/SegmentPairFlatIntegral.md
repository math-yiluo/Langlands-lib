# Continuation of the two-block flat intertwining integral

`SegmentPairProductFlatIntegralFor` transports the scalar continuation from center parameters \((0,-u)\) to the signed intertwining integral at arbitrary \((s_0,s_1)\), with \(u=s_0-s_1\), in either order of the block sizes. `SegmentPairFlatIntegralFor` gives this transport from the open-cell continuation when the lower block is no larger than the upper block.

The common exponent \(s_0\) contributes \(|\det g|_K^{s_0}\). This follows by factoring the matrix into its unipotent, Levi, and unitary parts. The Weyl element and unipotent in the open-cell argument have a product with determinant of absolute value one, so the common exponent is constant in the integration variable. The change to signed inversion coordinates preserves the measure and multiplies the section by the scalar Levi character of the sign. Dividing by this nonvanishing entire factor gives the continued signed integral.

The calculation carries the determinant integral reduction of Olshanskii, *Intertwining operators for principal nondegenerate series of representations of the group GL(n, C)*, §5.5, into the normalized induction coordinates used by Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.7, p. 625.
