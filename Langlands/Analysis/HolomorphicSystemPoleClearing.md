# Clearing poles of a descended logarithmic factor

On the principal logarithms of a punctured polydisc with radii at most \(1\), the absolute value of each imaginary part is at most \(\pi\), and the absolute value of each real part is \(-\log|z_i|\). Thus a bound by \(C\exp(K\sum_i|\operatorname{Re}w_i|)\) becomes a bound by \(C\) after multiplication by \(\prod_i z_i^m\) with \(m\geq K\).

For a bounded holomorphic function on a punctured polydisc, `extendVanishingPolydisc` multiplies by \(\prod_i z_i^2\) and sets the result to zero along the coordinate divisors. Near a point \(a\) whose \(j\)-th coordinate is zero, the factor \(z_j^2\) gives a bound by a constant times \(\|z-a\|^2\), because the other coordinates stay bounded. The Fréchet derivative at \(a\) is therefore zero. Off the divisors the function is a product of holomorphic functions. The result applies to functions with values in a complex normed space.

`norm_monomial_smul_logarithmicDescent_le` gives an explicit choice of degree.
Every integer degree at least the growth exponent suffices on a logarithmic
domain with nonpositive real bounds.

The proof of Casselman and Miličić, *Asymptotic behavior of matrix coefficients of admissible representations*, Appendix A.1, Theorem A.1.4, pp. 922–923, clears the poles of a period-invariant factor in logarithmic coordinates. The two extra powers per coordinate here shift the base power in the resulting expansion and give a direct extension by zero.
