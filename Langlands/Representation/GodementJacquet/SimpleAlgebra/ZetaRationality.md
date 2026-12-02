# Rational continuation of cuspidal zeta integrals

The module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaRationality`
proves absolute convergence and rational continuation for ordinary and inverse
cuspidal coefficients on a central simple algebra over a finite extension of
`ℚ_p`. It uses the given additive Haar measure, the weight of the published zeta
integral, and the shifted spectral variable `q^(-s)`.

## Scalar recurrence

Write `z` for the scalar image of the specified uniformizer and `c` for its
nonzero coefficient multiplier. For a test `Φ`, the difference
`Ψ(x) = Φ(x) − Φ(z⁻¹ x)` vanishes at zero. If the restriction of the coefficient
has compact scalar support, `Ψ f` has compact support on the unit group. Its
weighted integral in multiplicative Haar coordinates gives a Laurent polynomial
`A` because the reduced norm has locally constant integer order there.

In the unshifted parameter `u`, write `H(g) = Φ(g) f(g) |ν(g)|^u` on the units.
Then the unit integral for `Ψ` has integrand `H(g) − r H(z⁻¹ g)` with
`r = c q^(-n u)`. Outside the support of `Φ` this inverse orbit reaches a zero of
`H`, since the absolute value of the regular norm grows without bound on the
orbit. When `‖r‖ < 1`, the integrable difference and invariance under translation
imply that `H` is integrable and its integral is the integral of the difference
divided by `1 − r`. In the shifted spectral variable the denominator is a Laurent
polynomial of degree `n`. Evaluation of the quotient gives a regular rational
value throughout the indicated half-plane.

## Cuspidal coefficients

The unshifted inequality `‖r‖ < 1` is `Re u > a`, where
`a = log ‖c‖ / (n log q)`. Schur's lemma supplies the same `c` for all coefficients
of the admissible irreducible representation. Compact scalar support for each
cuspidal coefficient supplies the compact cutoff for the recurrence. The inverse
coefficient has scalar multiplier `c⁻¹` and its support has the inverse compact
cover. Hence `exists_cuspidal_simpleZetaValues` gives the two rational values and
absolute convergence on half-planes with unshifted abscissae `a` and `−a`, for
arbitrary Schwartz–Bruhat tests on the two sides. The rational functions use the
shift `(n − 1)/2`. The result `HasSimpleZetaValueAbove.hasShifted` records these
convergence and continuation facts in `HasShiftedSimpleZetaValue`.

## Origin

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, Proposition 4.4(1)–(2), printed pp. 48–51,
and §5, printed p. 70, prove convergence and rationality in the division and
absolutely cuspidal cases by isolating the scalar tail of the integral. The
finite difference isolates that tail in the same multiplicative coordinates for
both cases. The formal proof uses `CentralScalingRecurrence` for the geometric
quotient and `CompactMatrixLaurent` for the discrete-weight Laurent integral.
