# Real discrete-series character crossings

The reduction in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.4,
Lemma (ii), p. 612, uses elementary intertwiners between characters. For a
real unitary discrete block with parameter \(t\), `realBlockSupport` records
the exponents of these characters. Their real parts are zero for a character
block and \(t,-t\) for an induced block. Since \(2t\) is an integer, adding
or subtracting \(t\) from either of these real parts gives an integer.

For exponents \(x,y\) from blocks with parameters \(t_d,t_e\), the real part
of the crossing argument \(z+x-y\) differs from
\(\operatorname{Re}(z)-(t_d+t_e)\) by the integer
\((\operatorname{Re}(x)+t_d)-(\operatorname{Re}(y)-t_e)\).
The proof applies `RealRankOneMoments.chartRegularizer_ne_zero` to exclude
zeros of the reciprocal Gamma factors at that crossing.

`realPairChartDenominator` is the product over all pairs of positions in
the two exponent lists. It is entire and is nonzero off the same lattice
by the crossing result. The product over the inversions of the refined
swap is this denominator when the refined exponents permute the two
supports. The proof uses the crossing-coordinate bijection and invariance
of each finite product under permutations of its exponent list.
`real_discretePair_of_characterSupportDenominator`
assumes a presentation of the real swap integral with this denominator.
For the swap it invokes the scalar normalization result with the product
nonvanishing, and for the identity it uses the constant identity presentation.
