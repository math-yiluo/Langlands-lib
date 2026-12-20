# Twisted descent for the signed inverse transpose

`SignedDescentStatement` specializes the pushforward and fiber formula of
Varma, *On descent and the generic packet conjecture*, Theorem 4.5 and
Proposition 4.8(a), pp. 127–128 and §4.3, pp. 130–131, to `glTwist` as in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, §1.4, p. 18. The first
group variable is inverted relative to Varma.

Take a finite normed extension $E/F$ of nonarchimedean local fields of
characteristic zero with a nontrivial ultrametric norm and proper metric
on $F$. Both fields are in `Type`. For an $F$-automorphism $\sigma$ of $E$
with $\sigma^2=1$, write $G=\mathrm{GL}_n(E)$ and put

$$a(X)=J\,{}^t\!\sigma(X)J^{-1},\qquad \theta(g)=a(g^{-1}).$$

Here $J$ is the signed antidiagonal matrix with $J_{i,n-1-i}=(-1)^i$
using indices starting at zero. The $F$-linear map $a$ is `signedAdjoint`.
Let $\iota:H\to G$ identify a second countable locally compact totally
disconnected Hausdorff group topologically with the full fixed subgroup
of $\theta$. Take two-sided Haar measures $\mu,\nu$ on the Borel sets of
$G,H$ respectively. Write $d=\dim_F\ker(a-1)$ and $\delta=|2|_F^d$ using
the modulus for additive Haar measure.

There exists a conjugation-invariant clopen subset $V$ of $H$ containing
$1$ and all $m$ with $\iota(m)$ unipotent, together with a bilinear
pushforward $P$ of Schwartz–Bruhat tests for
$q(g,m)=g\iota(m)\theta(g)^{-1}$ on $G\times V$. Pairing $P(u,b)$ with a
test gives the integral of its pullback against $u\otimes b$ on $G\times V$.
The support lies in the image of the restricted tensor support. For $m\in V$,

$$P(u,b)(q(g,m))=\delta^{-1}\int_H u(g\iota(j))b(j^{-1}mj)\,d\nu(j).$$

This gives descent for tensor tests. Identifying a descended distribution
with a particular Fourier expansion requires further representation theory.
