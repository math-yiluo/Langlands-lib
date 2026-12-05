# Conjugation of local zeta integrals

Pointwise complex conjugation sends the two Whittaker characters for `ψ` to the
corresponding characters for `ψ.scale (-1)`. Conjugating a Whittaker functional
and composing it with the conjugate-space identification yields a complex-linear
functional on the conjugate representation. The `conjFunctional` transport
preserves nonzero functionals and gives correspondences in both directions for
the coefficient models and the Whittaker value sets.

In equal rank the test function is also conjugated. Its support and local
constancy are preserved by `conjSchwartzBruhat`. In unequal rank the rectangular
matrix variables and the integration measures are the same in both integrals.
The determinant weight at `s` conjugates to the weight at `conj s`. Using the
pointwise integrand identities, the proofs commute conjugation with the integrals
and transport integrability.

`equalRankZetaValues_conj` and `unequalRankZetaValues_conj` identify the rational
value sets for the conjugate data as the images of the original sets by
`conjRatFunc`. They use the transport of rational continuations and the
involutivity of conjugation to prove both inclusions. Applying
`IsNormalizedGenerator.conj` gives the coefficientwise transformation of the
L-polynomial. `IsPadicSymmetricLPolynomial.conj` expresses this for either
ordering of the two positive ranks.

The integral comparisons follow directly from the Library's equal- and
unequal-rank integral definitions. The passage from the rational value sets
to the L-polynomial uses the Laurent ideal description of Jacquet,
Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions* (1983),
Theorem 2.7, pp. 390–391.
