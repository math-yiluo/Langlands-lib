# A smooth test after the cubic substitution

Let $F$ be the upper local field of characteristic two containing a root
of $X^2+X+1$, with uniformizer $s$. Write $K=F^{\rm nr}$ and $a=s^3$
in $K$. Given a Galois quartic $D/K$ as in `IsQuartic K D a v`, take a
norm-one point $x$ with coordinate $1+av$. `UpperTestStatement` asserts
`HasSmoothTest` for this point. Thus a single smooth affine scheme over
$O=\mathcal O_K$ has two sections with equal reductions and a generic-fibre
map evaluating at the identity and at $x$.

The construction behind this assertion comes from “The upper group” in
`notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md`. Put $w=sv$,
so $w^4=s+s^3w$. With variables $B,C$, set
$$
P=C+sB^4+s^2B^3+s^3(C^4+BC^2)+s^4C^2+s^7BC^3+s^8C^3.
$$
The determinant in the basis $1,w,w^2,w^3$ gives
$$
N(1+s(Bw+Cw^3))=1+s^4P.
$$
On $P=0$ invert $\partial P/\partial C$ to obtain the smooth open. Both
$(0,0)$ and $(s,0)$ are sections reducing to the origin, where that
derivative is one. On the generic fibre the displayed norm identity yields
the required map, with second value $1+s^2w=1+av$.

The assertion asks for existence of a smooth test. The implication from
such a test to minimal congruent depth one is `SmoothCongruenceStatement`.
