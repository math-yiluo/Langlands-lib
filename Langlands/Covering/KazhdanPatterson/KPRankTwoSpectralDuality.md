# Positive duality for spectral square integrals

`squareMass m f` is the extended $L^2(m)$ norm of a nonnegative extended-real function. Its square is the integral of $f^2$. The Cauchy–Schwarz estimate `lintegral_density_le_squareMass` bounds the integral of $f$ against a measurable density $w$ by the product of the two norms.

Conversely, let $m$ be sigma-finite and $f$ measurable and everywhere finite. Suppose every nonnegative measurable $w$ of finite $L^2$ norm satisfies $\int wf\,dm\le C\|w\|_2$. Then `squareMass_le_of_density` gives $\|f\|_2\le C$. The measure $f^2m$ is sigma-finite, so take an increasing exhaustion by sets of finite $f^2m$ measure. Test with $f$ restricted to each set, cancel its norm when positive, and use continuity from below.

`squareMass_family` applies this argument to a measure-uniform estimate of the form

$$b\int f\,d\nu\le B\sup_y a(y)\sum_{i\in s}\int g_{i,y}\,d\nu,$$

where $0<b<\infty$ and $s$ is finite. If $a(y)\sum_{i\in s}\|g_{i,y}\|_2\le C$ for every $y$, choosing $d\nu=w\,dm$ and applying Cauchy–Schwarz to each summand gives $\|f\|_2\le BC/b$. This form is designed for the weighted finite sum of derivatives in `IsNormOneFamilyEstimate`.
