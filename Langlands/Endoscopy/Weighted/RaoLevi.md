# The unipotent orbit chart in a twisted Levi

The coordinates in Arthur, *The local behaviour of weighted orbital
integrals*, §5, p. 246, and §6, pp. 250–251, separate a unipotent class
in a Levi from the outer unipotent radical. For the local shift in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195, one needs this separation in a twisted
space. `RaoLeviStatement` states the following derived result, without
proof. It supplies the parametrization for [the orbit domain](RaoDomain.md)
and [the compact average](RaoRealization.md).

## Maps and normalizations

Work over a characteristic-zero nonarchimedean local field $F$. Write
$D$ for the group of a [radical orbit](RadicalTerms.md) $R$, with Levi
$L$, radical $N$ and torus parameter $a$. Use the rational point topology
on $D(F)$ with continuous group operations. Let $G_0$ be smooth affine,
with cocharacter $\chi$, and take a linear injection $i:F^\alpha\to
\operatorname{Lie}(G_0)(F)$ into the positive weights, with $\alpha$
finite. Assume a homomorphism $k:G_0\to D$ whose rational image lies in
$L(F)$ and commutes with every $a(b)$.

Let $P$ be a [parabolic chart](../SimultaneousTransfer/ParabolicIntegral.md)
from the twisted $M$-space $C$ to the twisted $G$-space $B$, with $G$ a
second countable Hausdorff topological group with its Borel structure.
Suppose $f:G_0(F)\simeq M$ is a topological group isomorphism and
$j:D(F)\to G$ a closed group embedding. Require $P.i\circ f=j\circ k$
on points and $P.U=j(N(F))$. Fix $o$ in the Levi space such that $P.j(o)$
commutes with $j(D(F))$ under the two actions.

Then $s(n)=j(n)$ induces a topological group isomorphism $N(F)\simeq P.U$.
There is a sigma-finite Haar measure $du$ on $N(F)$ carried by $s$ to
$P.du$. Every $P.i(m)$ commutes with every $j(a(b))$.

## Coordinates and action

There are points $E(x)=\exp(i(x))$ in the sense of the
[series graph](LocalExponential.md) and $\zeta(x)=k(E(x))\in L(F)$.
For all $x$, $\zeta(x)$ commutes with $a(b)$ for every $b$ and inverse
conjugation acts unipotently on `radicalSpace`. This is `R.Compatible`.
Indeed the adjoint representation pulled back along $k$ is among the
representations in [the positive weight calculation](RaoExponential.md),
and the differential image of the radical is Levi stable.

The map $(x,n)\mapsto\zeta(x)n$ is a closed embedding in $D(F)$. To see
why the hypotheses suffice, use $\xi(x)=o\cdot f(E(x))$. Its image
under $P.j$ is $P.j(o)\cdot j(\zeta(x))$. Thus the product map in the
ambient twisted space factors through $P$'s closed product embedding by
$(x,n)\mapsto(\xi(x),s(n))$. The right orbit map at $P.j(o)$ is a
homeomorphism. Finally for every exponential $p$ of $X_0$ and every
$q\in G_0(F)$,
$$
 \operatorname{Ad}(q^{-1})X_0=i(x)\quad\Longrightarrow\quad
 \xi(x)=f(q)^{-1}\cdot(o\cdot f(p))\cdot f(q).
$$
Here the two actions on the right belong to $C$. This uses the right
conjugation convention throughout.
