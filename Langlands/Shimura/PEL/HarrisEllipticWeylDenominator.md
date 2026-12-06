# The Weyl denominator on Harris diagonal tuples

At each place, use the integral type-A shift \((n-1,\ldots,0)\), and let
\(\Delta(x)=\prod_\tau\prod_{i<j}(x_{\tau,i}-x_{\tau,j})\). The definition
`harrisWeylDenominator` takes the product of determinants with entries
\(x_{\tau,i}^{n-1-j}\). The projective Vandermonde determinant formula gives
the product expression and its nonvanishing for pairwise distinct entries
at each place. The determinant expansion identifies \(\Delta(x)\) with the
full Weyl alternant of the monomial of weight \((n-1,\ldots,0)\) at each
place. Changing indices by inversion of permutations gives the pullback
action in that alternant.

The denominator at the diagonal order \(x\circ s_i\) is the original
denominator multiplied by the sign of \(s_i\). Permuting the rows of the
determinants gives this formula. Since the sign is its own reciprocal,
`harrisEllipticWeylQuotientSum` applies `harrisEllipticWeylAlternants_diagonal`
to sum signature-subgroup alternants divided by the respective denominators.
The result is the full Weyl alternant divided by \(\Delta(x)\).

`harrisFullWeylAlternant_pullback` gives the change of the full alternant
when its function is precomposed by an inverse permutation on each block.
Left multiplication by this family reindexes the sum and multiplies it
by the product of the signs.

This is the type-A denominator calculation for the comparison of the
discrete-series and algebraic characters in the proof of Lemma 3.1 of
Kottwitz, [*On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*](https://doi.org/10.1007/BF02100620), p. 659.
