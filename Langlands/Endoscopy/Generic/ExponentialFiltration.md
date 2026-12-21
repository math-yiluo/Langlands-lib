# Twisted compact tests from a split exponential chart

`ExponentialFiltrationStatement` combines `TwistedDualityStatement`,
`ChartContractionStatement`, `ExponentialBoundsStatement` and
`ExponentialCoordinatesStatement` to supply the compact subgroups and
paired coordinates of `TwistedFiltrationStatement`. It is a sufficient
criterion for the compact test comparison in twisted descent, motivated
by Varma, *On descent and the generic packet conjecture*, §5, especially
Remarks 5.25–5.26 and Lemmas 5.28–5.29.

## Exponential charts and pairings

Use the topological group and finite-dimensional space hypotheses in the
Lean statement over a characteristic zero ultrametric local field $F$.
Write $M=X\times Y$, $E=M\times T$. Let $\theta$ be a continuous
involution of $G$ fixing the image of a continuous injective homomorphism
$\iota:H\to G$. Take charts
$e:E\dashrightarrow G$ and $f:T\dashrightarrow H$ at zero. Near zero,
$\theta e(m,v)=e(-m,v)$. Throughout the source of $f$, require $(0,v)$ in
the source of $e$ and $\iota f(v)=e(0,v)$. In an ultrametric Banach
algebra, let $i$ be a continuous linear embedding and $\rho$ an injective
monoid homomorphism such that $\rho e(y)=\exp(i y)$ on the chart source.
The biadditive bracket $b$ maps under $i$ to the commutator and restricts
to a bracket $b'$ on $T$.

Take a unitary additive character $\psi$, a point $z\in T$, symmetric
nondegenerate forms $\gamma,\beta$ on $M,T$, and a bilinear form $\beta_0$
on $E$ with $\beta_0((0,z),(m,v))=\beta(z,v)$. Let $d,d'$ be skew for
the respective forms. Assume

$$
\beta(d'v,w)=\beta(z,b'(v,w)),\qquad
\beta_0((0,z),b((m,v),(n,w)))=\gamma(dm,n)+\beta(d'v,w).
$$

With $\pi(x,y)=(x,0)$ and a continuous linear projection $q$ on $T$,
assume $\gamma(d\pi m,n)=\gamma(dm,n-\pi n)$ and
$\beta(d'qv,w)=\beta(d'v,w-qw)$. Require $\pi$ to kill $\ker d$, $q$
to kill $\ker d'$ and $\beta(z,-)$ to vanish on $\ker q$.

## Conjugation and the character

Put $p=\pi\times q$. Take closed subgroups $U,Q$ and a locally constant
character $\chi$ on $U$, preserved by $\theta$ along with the factors.
The homomorphism $a:F^\times\to G$ is fixed pointwise by $\theta$.
Require the equivariance, direction, norm and contraction hypotheses of
`ChartContractionStatement` for $e,a,D,U,Q,p,C$. In particular, on a
common neighborhood of zero for every $t\ne0$, the conjugate
$g=a(t)e(y)a(t)^{-1}$ belongs to $U$ exactly when $p y=y$ and to $Q$
exactly when $p y=0$. On $U$ require

$$\chi(g)^{-1}=\psi(\beta_0(-t^{-2}(0,z),y)).$$

## Lattice, analytic hypotheses and conclusion

Suppose $\dim Y=\dim X+\ell$. Put $m=|2|_F$ using the Haar modulus,
$\delta=m^{\dim M}$ and $r=\sqrt{m^\ell}/\sqrt{\delta}$. There exist
a compact open additive subgroup $Z$ of $T$ and $s\in F^\times$ with
$|s|<1$ and $t_n=s^n\to0$. At every nonzero scale $c$,
$d'v\in cZ^\perp$ exactly when $v\in cZ+\ker d'$, with annihilator for
$\psi,\beta$.

For the resulting choices, use right invariant Haar measures $\mu,\nu$
on $G,H$, an open conjugation-invariant identity neighborhood $V$ containing
the target of $f$, and a bilinear operation $P$ satisfying `IsTwistedPush`
and `TwistedFibers` with factor $\delta$. Take a test $u$ of integral one
and an additive Haar measure $dT$ with $\nu(f(t_nZ))=dT(t_n Z)$ eventually.
Assume square homogeneity of all regular and lower distributions of the
germ $\Gamma$ in their indicated dimensions. The point $z$ misses every
lower support and all regular supports except possibly that of $r_0$.
Require `OrbitPatch` there for the selected distribution on
$z+t_n Z^\perp$ at radii `dilationRadius` of $t_n$.

Then a single family of compact types approximates $(U,\chi)$, is stable,
is eventually invariant under $\theta$ and satisfies `IsolatesCompact` for
$r_0$ with positive scalar $r$, Fourier transform for $\psi,\beta,dT$ and
lift `tensorLift f P u`. The construction leaves the analytic identities,
measure normalization and orbit geometry as hypotheses.
