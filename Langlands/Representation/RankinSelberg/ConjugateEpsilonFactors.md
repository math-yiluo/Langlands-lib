# Conjugation of Rankin–Selberg epsilon factors

At the character `ψ.scale (-1)`, the epsilon monomial of the conjugate pair
has the conjugate coefficient and the same integer exponent.
`IsPadicSymmetricEpsilonFactor.conj` states this transformation using the
same underlying additive Haar measure on both sides.

The proof conjugates the functional equations for fixed Whittaker functionals.
At equal rank `IsRowFourierPair.conj` transports the Fourier pair because the
kernel for `ψ.scale (-1)` is the conjugate of the kernel for `ψ`.
At unequal rank the proof uses the dual integral for each rectangular block
split. The arguments of the Weyl-transformed model functions are compatible
with pointwise conjugation. `HasModelMinusOneScalar.conj` transports the scalar
for the action of `-1` in the normalized equation. The rational continuation
and Laurent ideal lemmas then conjugate both rational value sets, their
normalized polynomials, and the equation itself.

Every nonzero functional on either conjugate model comes from an original
nonzero functional. This lets `IsEqualRankEpsilonFactor.conj` and
`IsUnequalRankEpsilonFactor.conj` transport the universal functional equation
in the epsilon relations. The rank case split gives the p-adic pair result.
The argument applies complex conjugation directly to the functional equations
of Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions* (1983),
Theorem 2.7, pp. 390–391, as formulated in the Library.
