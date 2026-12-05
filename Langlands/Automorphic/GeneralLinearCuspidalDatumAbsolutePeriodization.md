# Square integrability of absolute compact-profile periodization

`cuspidalDatumProfileSection` multiplies an inducing section by a complex
profile of the projected block heights. The function is expressed on the
adelic points of the general linear group scheme by the matrix comparison.
`CuspidalDatumAbsolutePeriodizationSquareIntegrable` asserts that the sum of
the absolute values of this function over rational parabolic cosets has finite
square integral on the norm-one rational quotient.

The theorem `cuspidalDatumAbsolutePeriodizationSquareIntegrable` assumes a
smooth compactly supported profile and a cuspidal datum section whose block
realizations are trivial on the positive split centres. It also assumes
relative cuspidality of the inducing section in the sense of
`StandardParabolicFamily.IsCuspidalAlong`. The hypotheses include positive
matrix dimension and compactness of the additive adele quotient.

The proof uses `cuspidalDatumProfileCosetCount` to enclose the support in a
rational parabolic invariant band. Pointwise Cauchy–Schwarz bounds the square
of the absolute periodization by the periodization of squares times the
band's coset count. `periodizationSquareIntegralBound` unfolds this majorant
to a weighted integral on the rational parabolic quotient. The Mellin
coordinates write the section on each Iwasawa slice as the inducing section
times a compact split profile. Relative cuspidality gives cuspidal Levi
slices, whose uniform weighted bounds yield finiteness by
`weightedCompactSplitProfileSquareIntegral`.
