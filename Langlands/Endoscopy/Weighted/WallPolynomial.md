# Polynomial expressions with a common wall denominator

This is an algebraic criterion for [triangular output](TriangularWalls.md)
in the unipotent substitution and evaluation of extremal vectors of Arthur,
*The local behaviour of weighted orbital integrals*, §3, (3.1)–(3.3) and
(3.8), pp. 236–239. It is used for the weights in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5, pp. 194–195.
The function algebra and the degree bound below are derived from the form
of the denominators in the substitution.

For a finite list $β$ of characters write $W(b)=\prod_j(b^{β_j}-1)$.
The subalgebra `wallAlgebra F ι β` of functions of the torus parameter $b$
and the integration variable $z\in F^ι$ is generated over $F$ by all torus
characters, all coordinates $z_i$ and the single function $y(b)=W(b)^{-1}$.
The functions are defined everywhere using $0^{-1}=0$.

`WallPolynomialStatement` assumes that $F$ is a field with continuous ring
operations, that each $β_j$ is nonzero and that $W$ is nowhere zero on a
set $T$ of torus parameters. For any finite family of finite vectors with
entries in this algebra there is a common integration degree $D$ making each
vector a `TriangularOutput T D`. Each entry is continuous in $z$ for every
fixed $b$. There is no assertion of continuity in $b$ across a wall.

Indeed, introduce one auxiliary variable of degree zero by $W y=1$ on $T$.
A monomial in the generators is a character times a monomial in $z$ times
a power of $y$. Products of characters are characters. Finite sums of these
terms give the required span expressions in `generated`, taking a common
upper bound on the degrees in $z$. At a fixed $b$ each expression is
polynomial in $z$, even when $W(b)=0$.
