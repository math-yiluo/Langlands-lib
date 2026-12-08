# Inverse powers of a positive affine function on an orthant

For \(a>0\), \(b_i>0\) and \(s>n\), `AffineOrthantPowerIntegralStatement` evaluates the integral
\[
\int_{(0,\infty)^n}\left(a+\sum_i b_i x_i\right)^{-s}\,dx
 = \frac{a^{n-s}}{\left(\prod_i b_i\right)\left(\prod_{k=1}^n(s-k)\right)} .
\]
The measure is the product of the restricted Lebesgue measures. The proof uses the affine substitution \(u=a+bt\) in one variable and the integral of a real power on \((a,\infty)\). Splitting off the first coordinate in the product and applying Tonelli's theorem lowers the exponent by one. Iterating this identity gives the formula, with the dimension-zero integral equal to the integrand at the unique point.
