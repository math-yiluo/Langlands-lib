# Convolution of nonnegative densities

On a measurable group with measurable multiplication and inversion, fix
an s-finite left invariant measure \(\mu\). For measurable
\(f,g,w\colon G\to[0,\infty]\), `nonnegativeConvolutionIntegral` gives
\[
\int_G (f*g)(z) w(z)\,d\mu(z)
=
\int_G f(x)\left(\int_G g(y) w(xy)\,d\mu(y)\right)d\mu(x),
\qquad
(f*g)(z)=\int_G f(x)g(x^{-1}z)\,d\mu(x).
\]
The proof uses Tonelli's theorem followed by the change of variables
\(z=xy\) in the inner integral. Using the constant weight one gives
multiplicativity of the mass. The convolution is `MeasureTheory.mlconvolution`, whose associativity gives the pointwise identity for measurable \(f,g,h\).

Left translation of the integration variable gives the rule that
inversion reverses the order of the factors. If a left translation
preserves \(f\), it preserves the convolution. If a right translation
preserves \(g\), it preserves the convolution.
