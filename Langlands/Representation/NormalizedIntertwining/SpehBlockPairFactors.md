# Rankin–Selberg factors of square-integrable blocks

The polynomial and epsilon factor used to normalize a standard intertwiner
are specified through Langlands quotient data. For an irreducible essentially
square-integrable block, the representation itself gives one-block quotient
data.

`IsBlockPairLPolynomial.toPadicRankLPolynomial` applies the multiplicativity
theorem of Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions*,
American Journal of Mathematics 105 (1983), Theorem 9.5, to the two one-block
data. The product has one term. Uniqueness identifies its polynomial with the
one in the given certificate, even when the data require a larger universe.
`IsBlockPairEpsilonFactor.toPadicRankEpsilonFactor` applies the epsilon
certificate in that larger universe to the same data. The coefficient product
and exponent sum specialize to the single pair's coefficient and exponent.

`IsBlockPairLPolynomial.eval_eq_prod_of_centeredQuotients` uses the constant
tempered block families and their centered exponents in the shifted
Rankin–Selberg product. `IsBlockPairEpsilonFactor.monomial_eq_prod_of_centeredQuotients`
uses the corresponding square-integrable data, choosing each twisted
epsilon factor by the real twist identity before evaluating the product.
The centered exponents change sign under reversal, so reindexing the inner
product writes the argument as a difference of constituent parameters. In
the normalizing factor the second centered quotient is the smooth dual of
the second Speh block.
