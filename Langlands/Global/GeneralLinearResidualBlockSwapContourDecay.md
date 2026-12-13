# Rapid decay of the compact-height weight on the two-block contour

The compact-height weight in the two-block Gram integrand decays faster
than every negative power of the imaginary parameter on a fixed strip
when the profiles are smooth and compactly supported. The source
Laplace transform supplies arbitrarily many powers of decay. The target
transform is uniformly bounded because its parameter has a real
direction and its real part ranges over a compact set of shifts.

The proof applies `compactHeightLaplace_uniform_decay` to each factor
using frequency \(t=\operatorname{Im}(z)/(2\pi)\) times its real
direction. This is the decay from the test profiles in the
two-block contour of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §II.2.

`HasPolynomialGrowthOnVerticalStrip` is the hypothesis on the pairing
with its possible simple pole cleared. Under this bound, multiplication
by the compact-height weight gives integrable values on the vertical
lines and vanishing horizontal integrals as the heights tend to infinity.
The whole-line contour shift then adds \(2\pi i\) times the product of the
weight and the cleared pairing at \(1\), with vertical integrals expressed
in the real imaginary-coordinate measure and multiplied by \(i\).
