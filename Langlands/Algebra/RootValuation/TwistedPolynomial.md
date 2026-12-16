# Descent of the twisted polynomial map

Goresky–Kottwitz–MacPherson, *Codimensions of root valuation strata*,
§7.1, pp. 15–16, obtain the map on the twisted Cartan by taking fixed
points over the tame extension. In §8.2, p. 18, they use bases to view
this map as a polynomial map between affine spaces. The following
coordinate formulation separates descent from the Jacobian calculation.

Let $V$ be an $n$-dimensional vector space over a field $k$, $B$ an
ordinary basis and $E$ a `TwistedBasis` for $w$ and the primitive
$\ell$-th root $\zeta$. Write $s_a$ for its shifts, so that
$w E_a=\zeta^{-s_a}E_a$. For a vector $f$ of $n$ polynomials in $n$
variables over $k$, `InvariantInBasis B w f` means that substitution
of the matrix of $w$ in $B$ fixes each polynomial. This is a polynomial
identity even over a finite field.

The matrix `E.matrix B` has column $a$ equal to the coordinates of
$E_a$ times $u^{s_a}$. With $t=u^\ell$, `E.IsTwist B f g` means

$$
 g(u^\ell,Z)= f((E.\mathrm{matrix}\ B)Z)
 \quad\text{in } k[[u]][Z]^n.
$$

Here the first argument on the left indicates the substitution in the
coefficients of $g\in k[[t]][Z]^n$, implemented by `PowerSeries.expand`.

`TwistedPolynomialStatement` asserts that for invariant $f$ such a $g$
exists uniquely. It also asserts that for every $x\in k[[t]]^n$, expanding
$g(x)$ in $u$ gives $f$ evaluated on `seriesCoordinates B (E.expand x)`,
the ordinary coordinates of the vector series with those coefficients.
The assertion concerns any invariant tuple. It needs no independence or
generation hypothesis on the polynomials.
