# Geometric sections of quotient torsors over a finite field

This is the passage from objects to cocycles in the description of the quotient
used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1, pp. 136–137
and 138–140. The formulation uses the actual fppf sheaf torsor of a quotient
object. It is an auxiliary statement and this module gives no proof.

Let a commutative locally finite type group scheme $G$ over a finite field $k$
act on a scheme $X$. Use the smooth representation instance for the discrete
module of geometric group points, as required by the continuous cochain complex.
For an object $A=(P,a)$ of the quotient, `GeoSection` means $P(\bar k)$.
The point `sectionPoint` of $X$ attached to $x$ is $m=a(x)$ and
`sectionTwist` is the unique $z_x(g)$ carrying $g(x)$ to $x$ by the left
action. In particular $z_x(\sigma)\sigma(m)=m$ for geometric Frobenius
$\sigma$. In the corresponding right torsor convention $x\cdot h=h^{-1}x$,
this same element satisfies $g(x)=x\cdot z_x(g)$.

`TorsorDescentStatement` asserts that geometric sections exist, that each is
defined over a finite intermediate field and that the function $z_x$ specifies
a unique continuous one-cocycle. For all $g$ it satisfies $z_x(g)g(m)=m$.

The finite extension comes from a closed point in a nonempty finite type
piece of a trivializing fppf cover. A different geometric section differs by a
geometric group point, also defined over a finite extension. Thus the section
has open stabilizer. Simple transitivity gives
$z_x(gh)=z_x(g)g(z_x(h))$, and equivariance of $a$ gives the point equation.
