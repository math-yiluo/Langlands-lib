# The ordinary Tate cup at a finite level

The left square of Kaletha, *Global rigid inner forms and multiplicities of
discrete automorphic representations*, Theorem 3.7.3, uses the ordinary
Tate–Nakayama map. `Index.TateCocycle.ordinaryCup` implements its cup
formula at the level of representatives, using the third Tate component
from §3.1. The formula works for cocharacters of the target of a morphism
of commutative group schemes. In the ordinary case one uses the identity
of the torus. The level must split the coefficient action.

Write $Q$ for the finite Galois group, $s$ for the image of $\sigma$,
$a$ for the ratio component, and $P_r$ for evaluation against the translate
by $r$ of a norm-zero divisor of degree zero. The cocycle is

$$
z(\sigma)=\prod_{r\in Q}P_{sr}(a(s,r)).
$$

`RatioCocycle.ordinaryCocycle` contracts the two-cocycle identity with
$P_{str}$, where $t$ is the image of $\tau$. The constant term disappears
by the norm condition. Permuting the indices by $r\mapsto tr$ and using
equivariance gives $z(\sigma\tau)=z(\sigma)\,\sigma z(\tau)$. The cocycle
is locally constant since it factors through the finite quotient.

Suppose $a(s,r)u(sr)=u(s)\,\sigma u(r)\,a'(s,r)$. Contracting again
shows $z'(\sigma)=g^{-1}z(\sigma)\,\sigma g$ for
$g=(\prod_r P_r(u(r)))^{-1}$. Thus the class depends only on the
cohomology class of the Tate cocycle. Degree zero removes dependence on
the reference place, and uniqueness of the fundamental Tate class gives
`IsFundamental.ordinaryCup_eq`. This comparison fixes the divisor and level.
