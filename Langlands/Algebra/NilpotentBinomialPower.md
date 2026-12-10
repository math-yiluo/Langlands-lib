# Binomial powers of a unipotent element

For an element \(N\) of an algebra over a commutative binomial ring, `nilpotentBinomialPower` evaluates the first \(d\) terms of the binomial series \((1+X)^s\) at \(N\). When \(N^d=0\), evaluation of truncated power series preserves products. Indeed, the product of the truncated polynomials agrees with the truncation of the product in degrees below \(d\), and the difference is divisible by \(X^d\), which evaluates to zero.

The binomial identity then gives addition of exponents as multiplication, and exponent \(-s\) gives the inverse of exponent \(s\). Natural-number exponents agree with the usual powers of \(1+N\). Binomial powers of commuting elements commute because the expressions are polynomials in those elements.

These identities give a polynomial way to cancel the unipotent part of a period shift on a generalized eigenspace. The logarithmic-coordinate monodromy factors motivating the construction occur in Casselman and Miličić, *Asymptotic behavior of matrix coefficients of admissible representations*, Appendix A.1, p. 921.
