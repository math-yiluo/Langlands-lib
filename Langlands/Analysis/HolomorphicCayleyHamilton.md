# Holomorphic Cayley–Hamilton identities

For an invertible endomorphism \(B\) of a finite-dimensional complex
space of dimension \(d\), write \(p_B\) for its characteristic
polynomial. `cayleyHamiltonPositivePowerCoefficient` gives the coefficient

\[
  c_j(B)=-\frac{[X^{j+1}]p_B}{[X^0]p_B}.
\]

`sum_cayleyHamiltonPositivePowerCoefficient` proves
\(\sum_{j=0}^{d-1} c_j(B)B^{j+1}=1\).
Cayley–Hamilton gives the sum of all the terms of \(p_B(B)\) as zero.
Its constant coefficient is \(\det(-B)\), which allows division by
that coefficient and gives the displayed positive-power formula.

For a family \(B(z)\), if every \(B(z)v\) is entire in \(z\), then the
matrix entries in a fixed basis are entire by continuous linear
evaluation in the basis coordinates. The characteristic coefficients
are polynomials in those entries, as expressed by
`Matrix.charpoly.univ_coeff_eval₂Hom`. Thus
`differentiable_charpoly_coeff_of_apply` proves entire dependence of
the characteristic coefficients, and
`differentiableOn_cayleyHamiltonPositivePowerCoefficient` proves
complex differentiability of the quotients on the invertible locus.

The positive powers are the ones used to replace the identity operator
by operators coming from convolution powers of a test function in
Bernstein and Krötz, *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, §12.1.5, Lemma 12.6.
