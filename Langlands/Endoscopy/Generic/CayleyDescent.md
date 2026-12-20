# Twisted descent for involutions in Cayley coordinates

`CayleyDescentStatement` gives sufficient conditions for the pushforward and
fiber calculation in Varma, *On descent and the generic packet conjecture*,
Theorem 4.5 and Proposition 4.8(a), pp. 127–128 and §4.3, pp. 130–131. The
first group variable is inverted relative to Varma.

Use second countable locally compact totally disconnected Hausdorff groups
$G,H$ with two-sided Haar measures $\mu,\nu$ on the Borel sets. A continuous
involution $\theta$ of $G$ has fixed subgroup the image of a continuous
injective homomorphism $\iota:H\to G$. Let $V\subset H$ be clopen and
conjugation invariant. For a faithful matrix representation $r$ over a
nontrivially normed field $F$ of characteristic zero, assume each root $z$
of the characteristic polynomial of $r(\iota(m))$, for $m\in V$, satisfies
$\|z-1\|<\|2\|$ in the specified algebraically closed ultrametric normed
extension of $F$.

Use proper ultrametric normed $F$-spaces $M,T$ with their Borel structures.
Let $A$ be a complete normed $F$-algebra with a faithful monoid homomorphism
$\rho:G\to A$ and a continuous linear map $i:M\times T\to A$ admitting a
continuous linear left inverse. Open charts $e:M\times T\to G$, $b:T\to H$
centered at the identities satisfy, near zero,

$$\rho(e(v))(1-i(v))=1+i(v),\quad
\rho(\iota(b(y)))(1-i(0,y))=1+i(0,y).$$

Assume an additive map on $A$ preserves the identity, reverses products,
sends $\rho(g)$ to $\rho(\theta(g)^{-1})$ and fixes $i(x,0)$. For each
$m\in V$, conjugation by $\rho(\iota(m)^{-1})$ acts via $C-1$ and $L$
on the two blocks of $i$, where $C$ is a continuous linear equivalence on
$M$ and $L$ a continuous linear map on $T$. Require the additive Haar character
of $C$ to equal a single $\delta>0$ throughout $V$.

There exists a bilinear map $P$ on Schwartz–Bruhat tests whose pairing with
each test on $G$ gives the integral of the tensor on $G\times V$ against the
test pulled back by $q(g,m)=g\iota(m)\theta(g)^{-1}$. Its support is contained
in the image under $q$ of the tensor support in $G\times V$, and for $m\in V$

$$P(u,b')(q(g,m))=\delta^{-1}\int_H u(g\iota(j))b'(j^{-1}mj)\,d\nu(j).$$

The assumptions leave the charts, linear actions and constant moving modulus
to be supplied in each application. No derivative or local measure comparison
is assumed.
