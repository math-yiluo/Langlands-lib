# Removing a possible common zero of the two normalizers

`MiddleUnit.compare` is a polynomial calculation for arbitrary epsilon
monomials. Set $d=s_0-s_1$, $x=q^{-d}$ and $u=q^{-1/2}$. Suppose
$Q(z)=P(uz)$ and $P(z)=k(-z)^n P(z^{-1})$ for $z\ne 0$, with $k\ne 0$,
$P(0)=1$ and $Q\ne 0$. The reference and refined scalar functions have values
$$
N=Q(u^2x),\qquad D=Q(x)E,\qquad
N'=P(ux)P(u^3x),\qquad D'=P(u^{-1}x)P(ux)E'.
$$
Here $E$ is the reference epsilon monomial and $E'$ is the product of the two
shifted ones. The desired cleared identity is $aND'=bN'D$.

Factor $Q(X)=(X-1)^mH(X)$ with $m$ its root multiplicity at one. Polynomial
division gives $H(1)\ne0$. Reversal gives
$$
P(u^{-1}x)=k(-u^{-1}x)^n Q(x^{-1})
=k(-u^{-1}x)^n(-x^{-1})^m(x-1)^mH(x^{-1}).
$$
Thus take
$$
a=H(x)E,\qquad b=k(-u^{-1}x)^n(-x^{-1})^mH(x^{-1})E'.
$$
`remove_root` establishes the polynomial part as a product identity, so it
continues to hold at $x=1$ regardless of the multiplicity. Both displayed
functions are nonzero there. `pairUniformizer` in the two orders realizes $x$
and $x^{-1}$ as regular functions. Polynomial evaluation and integral powers of
the pair uniformizer give the corresponding regular representatives, including
the shifts of the epsilon monomials.

Finally the product polynomial $P(uX)P(u^3X)$ has value one at zero. Its
composition with $x$ is continuous and cannot vanish everywhere, since the
real right half-line gives infinitely many spectral points. Its nonvanishing
set is the required nonempty open set.
