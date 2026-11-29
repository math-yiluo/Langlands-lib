# Taylor approximation with a Gaussian multiplier

Let `f` be a smooth complex-valued function on a finite-dimensional real Euclidean space. Suppose its derivative of order `n` has norm bounded by `C A^n` uniformly in space, with `C, A ≥ 0`. For every `b > 0`, the function `f(x) exp(-b ‖x‖²)` is a Schwartz function in the closure, for the Schwartz seminorm topology, of polynomial multiples of `exp(-b ‖x‖²)`.

The homogeneous Taylor coefficients at zero are evaluated on the diagonal of the iterated derivative. Expanding each diagonal coefficient in the coordinate basis gives a complex polynomial. After taking the derivative of order `i`, the degree `n` term is bounded by `C A^i (A ‖x‖)^(n-i) / (n-i)!` for `i ≤ n`. The exponential series bounds the last quotient by `2^(-(n-i)) exp(2 A ‖x‖)`.

For each fixed derivative order, differentiating the radial Gaussian gives a bound by a polynomial weight times that Gaussian. Completing the square absorbs the extra `exp(2 A ‖x‖)` into a Gaussian of half the original scale. The Leibniz inequality then gives a summable bound in every Schwartz seminorm. Completeness gives a limit of the multiplied Taylor polynomials, and the integral Taylor remainder identifies its pointwise value.

This estimate is derived for the polynomial Gaussian tests of Jacquet, *Archimedean Rankin–Selberg Integrals* (2009), Proposition 8.1, pp. 60–61, and their use in §15, pp. 108–109 of the author version. The source is registered as `jacquet-2009-archimedean-rankin-selberg`, SHA-256 `7a11766eadf25fb7452ce7faa193469791796f572fc654c8fe90a8608bb46afe`.
