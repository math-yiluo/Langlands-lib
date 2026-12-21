# Proof of twisted descent in an algebra with involution

`involutionDescent` proves [`InvolutionDescentStatement`](InvolutionDescent.md).
It constructs the charts and linear actions required by `cayleyDescent`
for the map
$$q(g,m)=g\iota(m)\theta(g)^{-1}.$$
Here the first group variable is the inverse of Varma's. The two-sided
Haar measures on $G$ and $H$ are the given $\mu$ and $\nu$ throughout.

The two summands of $a\in A$ are $(a+\sigma(a))/2$ and $(a-\sigma(a))/2$.
Use bases to identify the self-adjoint and skew-adjoint summands with finite
powers $M,T$ of the base field, and let $i:M\times T\to A$ add the two
components. This choice gives ultrametric coordinate spaces even when the
norm on $A$ is not ultrametric.

The twist is continuous and involutive since $\rho$ is an embedding and
$\rho(\theta(g))=\sigma(\rho(g^{-1}))$. Near $1$, membership in $\rho(G)$
is automatic. For $z=\rho(g)$ the equation $\sigma(z)z=1$ is equivalent to
$\theta(g)=g$, so locally it cuts out the image of $H$. Apply
`isometryChart` twice. The empty family of equations gives the ambient chart,
and the single equation for the form $1$ gives the fixed chart on $T$.

Use left multiplication on $A$ as a faithful matrix representation. For
$m\in V$ put $w=\rho(\iota(m))$. The given root bound applies directly
to this representation. Since $\sigma(w)=w^{-1}$, conjugation by $w^{-1}$
commutes with $\sigma$ and preserves both summands. Projecting in the chosen
coordinates yields the two actions $D,L$. In particular
$$w i(Dx,0)=i(x,0)w.$$
The characteristic polynomial of left multiplication by $w$ annihilates
$w$ by Cayley–Hamilton. Thus `movingSpectrum` gives the same root bound on
$D$, and `movingModulus` gives invertibility of $C=1+D$ and its additive
Haar character
$$\delta=|2|_F^{\dim_F M},\qquad \dim_F M=\dim_F\ker(\sigma-1).$$
Here $|2|_F$ is the modulus of multiplication by two on $F$. This positive
scalar $\delta$ is independent of $m$.

Applying `cayleyDescent` gives a bilinear pushforward $P$. Pairing
$P(u,b)$ with a test on $G$ against $\mu$ gives the integral of the
tensor $u\otimes b$ times the pullback of that test along $q$ against
$\mu\times\nu$ on $G\times V$. The support of $P(u,b)$ lies
in $q(\operatorname{supp}u\times(\operatorname{supp}b\cap V))$, and
for every $m\in V$,
$$P(u,b)(q(g,m))=\delta^{-1}\int_H u(g\iota(j))b(j^{-1}mj)\,d\nu(j).$$

The model is Sandeep Varma, *On descent and the generic packet conjecture*,
Theorem 4.5(c) and Proposition 4.8(a), pp. 127–128, and §4.3, pp. 130–131
(`varma-descent-generic-packet-2017-pdf`, SHA-256
`e906413801aee07fff242bd82c757bdd4cfa6741a8190dffd219db63d289199a`).
Proposition 4.8(a) states the measure comparison for semisimple image
points. In the algebra setting here the proof uses the explicit spectral
bound throughout $V$ and requires no semisimplicity assumption.
