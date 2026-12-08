# Finite sums of coefficients of Shahidi’s p-adic operator

The scalar integral of a finite sum of algebraic coefficients is the same sum of
coefficients of the operator values, assuming the sections lie in the convergence
domain and the summed scalar function is integrable.

The proof replaces the first smooth representation \(V\) by the finite
product \(\prod_i V\), with the original second factor \(W\). The coordinate
inclusions and projections are intertwiners. They induce tensor maps on
the coefficient spaces and preserve the covariance and right smoothness
of the source sections. The sum of the included sections belongs to the
convergence domain because the corresponding inclusions carry each weak
integral to a weak integral in the larger tensor. The representing vector
for their sum is the sum of those included values.

Composing each linear form with its tensor projection and adding gives
one linear form on the larger tensor. Applied to the lifted section, it
is the summed scalar integrand. The theorem
`shahidiIntertwining_eval_finset` applies `shahidiIntertwining_eval_linear`
to this one coefficient and then applies the same form to the sum of weak
integrals. This yields the original finite sum after transporting the
operator values back through `pairFlip.symm`.

This applies Shahidi, *Fourier transforms of intertwining operators and
Plancherel measures for GL(n)* (1984), (0.1), p. 72, in the coordinates used
for the finite-place factor of the global operator in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §II.1 and Lemma III.1.
