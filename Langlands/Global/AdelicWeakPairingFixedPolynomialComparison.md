# Comparison of a weak pairing with fixed component polynomials

`weakPairingFixedPolynomialComparison` proves
`WeakPairingFixedPolynomialComparisonStatement`. Fix the unitary weak
constant term pairing expansion at the identity central translate. Suppose
the first weak term has a finite square-integrable twisted part and an
orthogonal remainder, and the second weak term is a finite sum of
components. The individual normalized slice pairings are integrable
and represented by the supplied coroot polynomials and exponent differences.
On the regular locus, the regularized cone integral of the given expansion
is the sum of the orthant terms with those same polynomials and the scalar
coefficients of the twisted inducing vectors.

The proof absorbs each scalar in its inducing vector, using the
square-integrable induced submodule and the linearity of height twisting.
At the identity central translate the pairing integrand is a scalar times
the sum of the component integrands. This gives integrability and the
corresponding finite sum formula for the normalized slice pairing. Apply
`weakConstantTerm_regularizedConeIntegral_eq` to the finite list of all
pairs of labels, using the same polynomials scaled by the inducing
coefficients. The orthant term is linear in the polynomial, since the
shift and the finite weighted coefficient sum are linear. Moving the
coefficient outside gives the desired formula. This keeps the fixed symbols
used later in the Fourier evaluation of the retained labels.

The normalization and individual terms correspond to Delorme's (3.7)
and (7.9)–(7.12) in Patrick Delorme, *On the spectral theorem of Langlands*,
Advances in Mathematics 426 (2023), 109107, pp. 15 and 25. The registered
PDF `delorme-2023-spectral-theorem-langlands` has SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
