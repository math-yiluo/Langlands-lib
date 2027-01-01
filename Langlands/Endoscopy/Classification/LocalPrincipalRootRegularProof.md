# Polynomial avoidance for translated root norms

`PrincipalCuts.rootRegular` proves
[`RootRegularStatement`](LocalPrincipalRootRegular.md) by reducing each
failure of regularity to a finite set of parameters in the base field.
Fix $t\in F^\times$. For each $a\in F^\times$, write $a/t$ for the
quotient in $F^\times$ and for its image in any extension field $K$.

## A polynomial in one moving norm

For an injective map into a field, the equation $f(a)^n=c$ with $n>0$
restricts $f(a)$ to the roots of the nonzero polynomial $X^n-c$.
`finite_pow_fiber` pulls this finite set back along the injection.
For $a\in F^\times$, the image of $a/t$ in the extension field is
injective in $a$, and inversion handles negative exponents. Thus for
$m\ne 0$ each value of $z(a/t)^m$ has finite preimage, since $z$ is a
unit. In `finite_bad`, the hypothesis $P(z)\ne 0$ makes $P$ nonzero.
Taking preimages of its roots proves finiteness, and when $m=0$ there are
no exceptions.

## Simultaneous power constraints

For a finite set $S\subseteq F^\times$, `polynomial_of_finite` takes

$$
p_S(X)=\prod_{b\in S}(X-b)\in F[X].
$$

Each factor is a nonzero polynomial, so $p_S\ne 0$. Evaluating the
product at a unit $a$ gives $p_S(a)\ne 0$ exactly when $a\notin S$.
In `avoid`, $S$ is the finite union of the fibers $(a/t)^{m_i}=c_i$.
If $m_i=0$, the individual witness to avoidance gives $1\ne c_i$,
so that fiber is empty. Thus $p_S(a)\ne 0$ is equivalent to all the
inequalities holding at $a$. Over a finite field, the individual
witnesses may exist even when $S=F^\times$.

## A common polynomial for root lines

`argumentPoly` writes each branch of
[`rootArgument`](../SimultaneousTransfer/Bifactor.md) as a polynomial
in the norm over the splitting field. With dual norm $s$ and $a$-datum
$d$, the polynomial is $1$ when $s=1$. Otherwise it is $X+1$ for a
type-two root with $s=-1$, $(X^2-1)d^{-1}$ for the remaining type-two
roots and $(X-1)d^{-1}$ when the type-two flag is false.
The identity `argumentPoly_eval` and `RestrictedRoots.regular` give
nonvanishing at the original norm.
`finite_irregular` applies `finite_bad` and takes a finite union over the
roots. `regular_family` then takes a finite union over the family of root
lines. Only the exceptional base parameters enter the product of linear
factors, so the splitting fields can vary. The original parameter $t$
lies outside this union because translation by $t/t$ fixes every norm.
Hence the common polynomial is nonzero at $t$.
