# Casimir evaluation at the identity

For unitary inducing data $\sigma$ on the zero Levi of $P$ and complex
parameter $x$, `leviEval` sends a smooth induced section $F$ to its value
at the identity as an element of the smooth vectors of $\sigma$. This is
the composite of the smooth Hilbert realization with `smoothLeviEvaluation`
from `SmoothInductionLeviValues`. Forgetting to the Hilbert space gives
$F(1)$ by `smoothInductionLeviValues_apply`.

The zero Levi derivative intertwines with evaluation by
`hasLieDerivative_smoothHilbertEvaluation`. Injectivity of the inclusion
of smooth vectors in the Hilbert space transfers the split and nilradical
formulas of `ArchimedeanMomentDerivative` to this smooth evaluation. The
former acts by $x+\rho_P$ and the latter gives zero.

`smoothTraceCasimir` contracts two derivatives on the smooth vectors
of a Hilbert representation using the regular trace basis and dual.
`leviEval_indCentral` gives
$$
 \operatorname{ev}_1\big((C_G-\chi_P(x))F\big)
   = C_{M_P}\operatorname{ev}_1(F).
$$
Indeed, evaluation of `indCasimir_decomposition` at the inducing parabolic
kills the ordered nilradical terms. The shifted split factors give exactly
$\chi_P(x)$, and the zero Levi sum intertwines term by term.

`map_aeval_apply_of_intertwines` extends an intertwining identity to
polynomials by induction on powers and addition of monomials. Apply this
to both evaluation and translation. If a polynomial annihilates $C_{M_P}$
on the smooth vectors of $\sigma$, evaluation kills its action on the
adjusted ambient Casimir. Translating the input by $g^{-1}$ gives vanishing
at any $g$. Thus `aeval_indCentral_eq_zero` uses the same polynomial for
every $x$.
