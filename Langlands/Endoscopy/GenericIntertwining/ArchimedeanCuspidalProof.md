# Entire nonvanishing Jacquet families for discrete series data

`cuspidalJacquetExistence` proves `CuspidalJacquetExistence` for the fixed
nonzero inducing Whittaker functional $\omega$. The functional is required
to be continuous on smooth vectors. The integral uses the given Haar
measure, the right covariant section evaluated at $n^{-1}w_0$, and the
inverse of the given character at $n$.

This is the existence and pointwise nonvanishing assertion associated with
Wallach, *Real Reductive Groups II*, Theorem 15.4.1, p. 381. The conventions
for the open cell are explained in `ArchimedeanCuspidalStatement`.

## Proof

`derivedJacquetConvergence` gives a single translated positive cone on which
the integrals converge absolutely for every smooth Whittaker form in the
span of the derivatives of $\omega$ on smooth vectors. The empty word
includes $\omega$ itself.

`derivedJacquetContinuation` uses this common cone to continue the Jacquet
integral by weighted moments. It gives one family $\Omega$ of Whittaker
functionals agreeing with the integral on a translated positive cone.
For every complex affine line of parameters and every flat family of
sections along it, evaluation of this same $\Omega$ is entire.

Apply `cuspidalJacquetNonvanishing` to $\Omega$ with its `EntireJacquet`
property. The resulting $\Omega(x)\ne 0$ for every exponent $x$ supplies
the last conjunct of the conclusion.
