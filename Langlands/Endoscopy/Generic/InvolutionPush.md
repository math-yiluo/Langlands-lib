# Twisted pushforward in split exponential coordinates

`InvolutionPushStatement` derives the analytic inputs to
`ExponentialFiltrationStatement` from the same split algebra realization
that gives `InvolutionExponentialStatement`. The other ingredients are
`SpectralNeighborhoodStatement`, `InvolutionDescentStatement` and
`Tempered.ExponentialHaarStatement`.

Work over a characteristic zero ultrametric local field $F$. The Hausdorff,
locally compact, totally disconnected, second countable groups $G,H$ carry
their Borel measurable structures. Let $\rho:G\to A$ be a multiplicative
open embedding in a finite dimensional normed algebra, and let
$\iota:H\to G$ embed $H$ topologically as the fixed group of $\theta$.
A continuous linear unital anti-homomorphism $\sigma$ is required to
satisfy $\sigma\rho(g)=\rho(\theta(g)^{-1})$. Under the continuous linear
identification $i:M\times T\to A$ of finite dimensional normed spaces,
$-\sigma$ acts by $r(m,t)=(-m,t)$. Use the Borel structure on $T$.

Then $\theta$ is a continuous involution. There are a clopen
conjugation-invariant identity neighborhood $V$ in $H$ and open partial
homeomorphisms $e:M\times T\dashrightarrow G$, $f:T\dashrightarrow H$
sending zero to the identity. On its reflection-stable source, $e$ realizes
$\exp\circ i$ through $\rho$, with $\theta e=e r$. If $y,w$ lie there and
$i(w)=\rho(g)i(y)\rho(g^{-1})$, then $e(w)=g e(y)g^{-1}$. On the source
of $f$, $(0,v)$ lies in the source of $e$ and $\iota f(v)=e(0,v)$. The
target of $f$ is contained in $V$.

Take any two-sided Haar measures $\mu,\nu$ on $G,H$, any additive Haar
measure $dT$ on $T$, and any compact open additive subgroup $Z$ of $T$.
A positive rescaling $c\nu$ is again two-sided Haar and admits a twisted
pushforward $P$ with $\mu$ on $V$, in the sense of `IsTwistedPush` and
`TwistedFibers`. The fiber denominator is the scalar Haar modulus of $2$
on $F$ raised to $\dim_F M$. There is a Schwartz–Bruhat test $u$ on $G$
of $\mu$-integral one. With the same $c$, for every sequence of nonzero
scalars $t_n$ tending to zero, eventually
$$
 (c\nu)(f(t_n Z))=dT(t_n Z)
$$
in real measure values. The conclusion supplies no orbit patch or germ
expansion.
