# Termwise differentiation of polynomial-exponential series on a line

`Langlands.Analysis.polynomialExponentialLineDerivative` applies to a series
\(\sum_i p_i(t)e^{z_i t}\) on an open subset of \(\mathbb R\). It assumes
absolute summability at each point, a common degree bound for the polynomials
and a uniform bound on \(\lvert\operatorname{Im} z_i\rvert\). The derivative
exists and is the sum of the series with terms
\((p_i'(t)+z_i p_i(t))e^{z_i t}\).

On a complex disk about each real point, Lagrange interpolation controls each
polynomial by finitely many real samples on both sides of the disk. For positive
real frequencies the exponential on the disk is bounded by the exponential at
the samples on the right, up to a common factor from the imaginary frequencies.
For negative real frequencies the samples on the left give the bound. The
absolute sums at those sample points provide a summable uniform majorant on
the disk. The holomorphic differentiation theorem for such sums gives the
derivative identity, which restricts to the real line.

This lemma provides a termwise differentiation argument on open split lines
for the polynomial-exponential expansions used by Langlands, *On the
Classification of Irreducible Representations of Real Algebraic Groups* (1973),
Section 4, pp. 65–68. Bounded imaginary frequencies arise when exponents
differ from a finite set of leading exponents by real root sums.
