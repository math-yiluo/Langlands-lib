# Density of polynomial Gaussians in Schwartz space

For every `b > 0`, the functions `x ↦ p(x) exp(-b ‖x‖²)` with complex coordinate polynomial `p` are dense in the full Schwartz topology on a finite-dimensional real Euclidean space.

The Fourier transforms of compactly supported Schwartz functions are dense by Fourier inversion and the density of compactly supported tests. A compact support lies in a ball. Differentiating its Fourier integral bounds the derivative of order `n` by the integral of the absolute value of the input times the `n`-th power of a constant depending on the radius. The Gaussian Taylor approximation therefore puts the Gaussian multiples of these Fourier transforms in the polynomial Gaussian closure. Gaussian multiplication is continuous, so the same holds for its whole range.

Each compactly supported Schwartz function belongs to that range. Multiplying it by the reciprocal Gaussian preserves smoothness and compact support, and multiplication by the Gaussian recovers the original function. Density of compactly supported tests finishes the proof.

This is a derived density argument for the polynomial Gaussian tests in Jacquet, *Archimedean Rankin–Selberg Integrals* (2009), Proposition 8.1, pp. 60–61, and §15, pp. 108–109 of the author version. The source is registered as `jacquet-2009-archimedean-rankin-selberg`, SHA-256 `7a11766eadf25fb7452ce7faa193469791796f572fc654c8fe90a8608bb46afe`.
