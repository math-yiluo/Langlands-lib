# Transferring opposite radical derivatives

For a generic Jacquet cell write $g=n^{-1}w$ with $w$ the long representative.
`weightedCell` multiplies the usual Jacquet integrand by $f(g)$.
In `tangentCell` the section value $F(g)$ is replaced by the value at one of
$d\pi(X)\pi(g^{-1})F$. Here $\pi$ denotes normalized induction.

`JacquetRadicalTransfer` states that for $X$ in the opposite nilradical and
$f$ in the algebra of adjoint coefficients, the integral of `tangentCell`
equals the integral of `weightedCell` for some weight $d$ in the same algebra.
This weight works for every unitary inducing representation, parameter and
smooth section, provided the inducing form composed with evaluation at one is
continuous in the smooth induction topology and the three densities (original,
tangent and transferred) are integrable. The form itself is an algebraic dual
vector.

This is an internal integration by parts identity for constructing invariant
spaces of Jacquet moments. Left translation of $n$ by $w\exp(tX)w^{-1}$ gives
right translation of $g$ by $\exp(-tX)$. Left Haar invariance therefore leads
to the stated transfer, with contributions from differentiating both the
weight and the inverse character. Right derivatives preserve the algebra of
adjoint coefficients by `isRightDerivClosed_adCoeffAlgebra`.
