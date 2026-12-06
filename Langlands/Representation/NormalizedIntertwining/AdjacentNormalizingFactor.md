# The factors of an adjacent block exchange

`permutationInversions_adjacentSwap` specializes the inversion-count identity
for a simple reflection from `Langlands.Group.GL.InversionRoots`. The adjacent
pair \((i,j)\) is an inversion since \(i<j\) and the swap reverses it. The
inversion set has cardinality one, so this pair determines the set.

`pairNormalizingNumerator` and `pairNormalizingDenominator` express the two
single-pair factors in the multiplicative coordinate \(z=q^{-x}\). For a
polynomial \(P\) and epsilon coefficient and exponent \((c,m)\), their values
are \(P(q^{-1}z)\) and \(P(z)\,c\,z^m\).

The specialization lemmas reduce the products in `NormalizingFactor` to the
singleton with \(x=s_i-s_j\), \(P=L_{ij}\), and \((c,m)=e_{ij}\).
The numerator uses `spectralPoint_add` to rewrite the shift by one as
multiplication by \(q^{-1}\). The denominator unfolds the epsilon monomial.

The adjacent transposition calculation uses `GeneralLinear.permutationInversions_adjacentSwap` from `InversionRoots`.
