# Rational coset counts for compact cuspidal datum profiles

Fix the standard block parabolic of a general linear group and a closed
matrix representation of positive dimension. For every compact set of
projected block heights, `CuspidalDatumProfileCosetCountStatement` supplies
a measurable band in the ambient adelic group. It is invariant under left
multiplication by rational points of the parabolic. It contains every
norm-one element with projected block heights in the compact set. The
number of rational parabolic cosets whose translates of an ambient element
lie in the band is bounded by a constant times a nonnegative power of the
matrix height of that element.

The proof applies `Chevalley.exists_line_stabilizer` to the parabolic
embedding. The resulting projective embedding of the rational cosets
supplies the character used in `ParabolicHeightBandCosetBoundStatement`.
`cuspidalDatumProfileHeightBand` gives a lower bound for that character
height on the inverse image of the compact set. The corresponding closed
lower band has the required invariance by Iwasawa height invariance under
rational parabolic points. The summable estimate for the coset indicators
then bounds its count.

`nonnegativePeriodization_parabolic_normOne` identifies nonnegative
periodization on the norm-one group with restriction of the ambient
periodization for a rational parabolic invariant function. The equivalence
`normOneParabolicRationalCosetsEquiv` matches the two coset spaces. The
chosen representatives of a matched pair differ by left multiplication
by a rational parabolic point, so they give equal summands.
