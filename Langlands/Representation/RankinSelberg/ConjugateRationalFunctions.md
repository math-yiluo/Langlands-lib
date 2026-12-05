# Coefficientwise conjugation in the Rankin–Selberg functional equation

`conjRatFunc` is the ring endomorphism of `RatFunc ℂ` induced by mapping polynomial
coefficients by complex conjugation. It fixes `X`, is involutive, and carries the
reduced numerator and denominator to their conjugates. In particular,
`eval_conjRatFunc` identifies evaluation at `z` with conjugation of the evaluation
at `conj z`. The denominator evaluation lemmas transport the nonvanishing
conditions for this identity.

The spectral variable `q^(-s)` is sent by complex conjugation to `q^(-conj s)`.
The proof uses the real logarithm of the nonnegative base of the complex power,
with the zero base handled separately. Thus `HasRationalContinuation.conj` uses
the same right half-plane, since `s` and `conj s` have the same real part.
`NormalizedFunctionalEquation.conj` applies the original identity at `conj s`
and conjugates its two sides. This maps the coefficients of both L-polynomials,
the scalar in the equation, and the coefficient of the epsilon monomial while
preserving all the exponents.

`IsNormalizedGenerator.conj` uses conjugation of the Laurent coefficient ring.
On the image set of zeta values, conjugation preserves the normalized constant
term, the Laurent denominator-clearing property, and membership of the reciprocal
polynomial in the Laurent span.

These are algebraic consequences of the Library's rational continuation,
Laurent ideal, and normalized functional equation. The Laurent ideal and
functional equation conventions come from Jacquet, Piatetski-Shapiro and
Shalika, *Rankin–Selberg convolutions* (1983), Theorem 2.7, pp. 390–391.
