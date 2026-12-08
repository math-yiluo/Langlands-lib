# Binomial powers of unipotent matrices

Let \(k\) be a field of characteristic zero and \(R\) a commutative
\(k\)-algebra. For a square matrix \(1+X\) over \(R\) with \(X^{d+1}=0\),
`binomialPower` is the finite sum

\[
B_X(t)=\sum_{j=0}^{d}\frac{t(t-1)\cdots(t-j+1)}{j!}X^j .
\]

`UnipotentMatrixPowerPolynomialStatement` says that evaluating this sum
at the image of \(1/n\) in \(R\) gives a two-sided inverse to the
\(n\)th power map on matrices satisfying the given unipotence bound.
The map uses only addition, multiplication, and scalar coefficients
from the base field.

The proof uses the binomial theorem for the commuting matrices \(1\)
and \(X\) to obtain \(B_X(m)=(1+X)^m\) at each nonnegative integer
\(m\). The truncation is exact since \(X^{d+1}=0\).
`polynomial_eq_zero_of_eval_natCast` shows that polynomial
identities can be checked at these integers even when \(R\) has zero
divisors. Factoring off a linear term at an integer root lowers the
degree. Any two distinct integers have a difference that is a unit
in \(R\), so the remaining integer roots persist in the quotient.

The identities
\(B_X(t)^n=B_X(nt)\) and
\(B_{(1+X)^n-1}(t)=B_X(nt)\) follow entry by entry by checking integer
values. Substituting \(t=1/n\) and using \(B_X(1)=1+X\) gives both
inverse identities. The difference \(B_X(t)-1\) is \(X\) times a
polynomial in \(X\), so its \((d+1)\)st power vanishes and \(B_X(t)\)
is a unit. The sum also commutes with homomorphisms of coefficient
algebras, which permits specialization from the polynomial parameter
to a chosen scalar.
