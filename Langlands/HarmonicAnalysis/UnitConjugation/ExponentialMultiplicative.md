# Multiplicative maps in small exponential coordinates

Let \(f\) be a unital multiplicative map between complete ultrametric
normed algebras over a characteristic-zero normed field. Suppose \(f\)
has Fréchet derivative \(D\) at \(1\), and some nonzero natural number
\(p\) has norm less than one in the base field. This last condition
holds over \(\mathbb Q_p\).

`commutesWithExponentialNearZero_of_hasFDerivAt` proves
\(f(\exp X)=\exp(DX)\) near \(X=0\). The small exponential chart gives
\(Y\) with \(f(\exp X)=\exp Y\). Multiplicativity and the exponential
addition law identify \(f(\exp(p^nX))\) with \(\exp(p^nY)\).
Since \(p^n\) tends to zero through nonzero scalars, the difference
quotients of these two curves have the same limit. The derivatives
are \(DX\) and \(Y\), so uniqueness of limits gives the identity.

The argument derives compatibility from the small exponential chart
in `SmallExponentialSubalgebra` and the chain rule at the identity.
