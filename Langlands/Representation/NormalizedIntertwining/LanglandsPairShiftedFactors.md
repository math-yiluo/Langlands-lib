# Pair factors on Langlands data

The product formula of Jacquet–Piatetski-Shapiro–Shalika (1983), Proposition
9.4, and the unramified twist identities of Henniart (1993), §4.4, compare pair
factors of Langlands quotients with the pair factors of their inducing data.

`IsLanglandsPairLPolynomial.eval_eq_prod_realTwists` chooses the supplied
tempered quotient data and computes the L-polynomial of the pair on their
standard modules. Uniqueness matches the block polynomials with the twice
rescaled polynomials of the untwisted blocks. Evaluating the rescalings moves
the spectral variable by the sum of the two exponents.

`IsPadicRankEpsilonFactor.exists_twist_real` applies the epsilon twist
identity to each of the two blocks. `IsLanglandsPairEpsilonFactor.monomial_eq_prod`
uses the chosen essentially square-integrable quotient data and the
uniqueness of the corresponding block-factor product.

The saturation lemmas let these evaluations use data with block carriers
in the larger of the field and the original carrier universes. For the
L-polynomial, lifting the smaller data preserves the standard modules up
to equivalence, so the two certificates give the same polynomial. For the
epsilon monomial, uniqueness compares the two certificates after descent
of the large-universe certificate.
