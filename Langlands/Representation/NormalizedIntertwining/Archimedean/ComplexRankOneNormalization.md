# The normalized complex swap on compact row vectors

`ComplexRankOneNormalizationStatement` computes the numerator of the
normalized swap on the compact row vectors for the two-character induction.
At a nonreal effective exponent difference, with regular unnormalized
witness, the numerator evaluates to its presentation denominator times the
opposite compact row vector with scalar
\[
|a|\,\varepsilon(s_0-s_1,d_0d_1^{-1},\psi_a)\,
\begin{cases}(-1)^m & r=0,\\1 & r=1.\end{cases}
\]
Here \(a\) scales the additive character and \(m\) is the absolute difference
of the angular weights.

The Gamma recurrence expresses the ratio of the two reciprocal L-factors
as \((u+m/2)/(2\pi)\), where \(u\) is the effective difference. The
unnormalized row formula has the factor \(2|a|\pi\) from the self-dual
measure, so the cleared normalization identity yields the stated scalar.
At a nonreal difference the reciprocal Gamma factor at \(u+m/2+1\)
is nonzero.

`complexRankOneNormalizedRowScalar_swap` multiplies the two scalars at
the exchanged data and parameters. The character values are inverse and
the powers of \(|a|\) cancel. The epsilon phases contribute \(i^{2m}\),
which cancels the sign from the two rows. The computation derives from
the Library's complex Tate factors and the definition of the normalized
intertwiner.
