# Strict adjacent singleton presentations

Throughout, `F` is `ℝ` or `ℂ`, the blocks `π_k` have size one, and the character model hypotheses hold: for character data `d_k` (a real or complex character `χ_k` of `GL_1(F)` with exponent `e_k`), the function `g ↦ χ_k(g)` belongs to the space of `π_k` (`hχmem`), and every compact-finite vector `v` of `π_k` satisfies `v(g) = χ_k(g) v(1)` (`hχ`).

Fix an adjacent pair `j = i + 1` and write `u(s) = s_i − s_j + e_i − e_j` for the effective exponent difference. `IsAdjacentPresentationOnHalfPlane μ e P` requires that at every `s` with `Re(u(s)) > 0` the family `P` is regular and its value is the defining intertwining integral for the additive Haar measure `μ`. `IsAdjacentPresentationOnHalfPlane.isUnnormalizedPresentation` shows that such a family is an unnormalized presentation, with threshold given by the difference of the real parts of the inducing exponents.

`exists_real_adjacentSingleton_strictPresentation` and `exists_complex_adjacentSingleton_strictPresentation` give, for the supplied additive Haar measure `μ`, one family `P` satisfying `IsAdjacentPresentationOnHalfPlane μ e P` whose value `P.value s` is nonzero at every `s` with `Re(u(s)) > 0`.

The theorems with suffix `_with_denominator` also give an entire function \(d\) on \(\mathbb C\), with \(d\) nonzero as a function, such that \(P.\mathrm{den}(s)=d(s_i-s_j)\) for every \(s\). The continuation construction uses the rank-one regularizer at \(u(s)\) for the denominator. Translating the regularizer by \(e_i-e_j\) gives \(d\), and its nonvanishing at an effective difference in the half-plane shows that \(d\) is nonzero.

The real and complex existence theorems use the entire continuation of the regularized compact coefficients. Over \(\mathbb R\), the regularizer uses the product of the two reciprocal Gamma factors for the parities. Over \(\mathbb C\), it uses the reciprocal Gamma factor indexed by the parity of the weight difference. Both regularizers are nonzero on the strict half-plane. The continuation of the compact coefficients constructs a single family of intertwining maps whose values agree with the integral throughout that half-plane.

The pointwise rank-one integral nonvanishing theorems (`RealSingletonStrictIntegral`, `ComplexSingletonStrictIntegral`) give nonzero values of these presentations throughout the same region.

Mœglin–Waldspurger define the unnormalized operator `M` for the self-dual Haar measure and the normalized operator `N = r⁻¹ M` on p. 607. On pp. 608–609 they invoke the strictly ordered case of property (2) for `N` on tempered blocks and apply it to regrouped blocks. The present unnormalized construction for singleton character data and an arbitrary additive Haar measure is not stated there; it is a derived input to a proof of that strict-chamber result. [Mœglin–Waldspurger, §I.1, pp. 607–609](https://www.numdam.org/articles/10.24033/asens.1595/)
