# Conjugation and exchange of factors of Langlands quotients

`langlandsPairLPolynomial_conjugate_swap` compares a quotient pair with a
pair obtained by conjugating each representation and exchanging their order.
The proof conjugates the tempered data, transports the standard modules and
their quotient maps, and applies the L-polynomial conjugation at
`ψ.scale (-1)`. Independence under additive-character scaling and symmetry
return the resulting relation to the original character and the exchanged
order. Uniqueness of the normalized L-polynomial identifies the coefficients.

`langlandsPairEpsilonFactor_conjugate_swap` uses the square-integrable
Langlands data and the block product formula of Henniart, *Une
caractérisation de la correspondance de Langlands locale pour GL(n)* (2002),
§2.8, p. 596. For each block pair with ranks `n_i` and `t_j`, conjugation
gives the conjugate epsilon monomial at `ψ.scale (-1)`. Scaling back by
`-1` leaves the Haar measure, valuation contribution, and absolute-value
contribution unchanged. The coefficient is multiplied by
`ω_i(-1) ^ t_j * ω'_j(-1) ^ n_i`, where the characters belong to the
conjugate block representations. The equal-rank exchange uses the
Whittaker witnesses in the epsilon relation and generic multiplicity one.
Unequal-rank exchange follows from the larger-rank-first definition.
Uniqueness then identifies each block monomial in the exchanged data.

In the product of all block comparisons, the exponent sums agree by exchanging
the block indices. The two central-character products acquire the total ranks
of the opposite factors as their powers. The scalar action on normalized
induction is the product of the scalar actions of the inducing blocks. It
descends along each surjective quotient map, so the two products at `-1` are
the scalars on the conjugate quotient representations.
