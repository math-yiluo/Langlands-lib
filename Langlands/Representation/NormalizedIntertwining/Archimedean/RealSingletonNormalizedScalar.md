# The scalar of a normalized real singleton exchange

The lowest Fourier mode of the unnormalized real singleton exchange
contributes a real Gamma quotient, the scaling of the additive Haar
measure, and a parity phase. `realNormalizedCharacterSwapScalar`
is the product of the Haar and parity factor with the epsilon factor
in the normalization, after cancellation of the Gamma quotient.

Writing \(u=z+t_c-t_d\) for the effective exponent difference and
\(\epsilon\) for the parity of the pair, the scalar is
\(\lvert a\rvert^u(-\operatorname{sgn} a)^\epsilon\).
The formula uses the self-dual Haar scale \(\lvert a\rvert^{1/2}\)
and the real rank-one epsilon factor. Reversing the exchange keeps
the parity and replaces \(u\) by \(-u\).
`RealNormalizedCharacterSwapScalarInverseStatement` follows from
multiplication of the absolute-value powers and squaring the sign.

The computation uses the scalar normalization of Mœglin–Waldspurger,
§I.1, with the real local factors and additive measure of
`realParameterSystem`. [Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)
