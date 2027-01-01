# Fourier support on a transverse factor

`ConicDescent.translation` and `ConicDescent.conic` supply the Fourier arguments
for descent. Write $A$ for the Fourier transform for the given Haar measure
and symmetric pairing. The bicharacter inversion formula gives
$A^2 f(x)=c f(-x)$ with $c\ne 0$. If $D$ annihilates $A$ of tests vanishing
on $N$, then $D f=0$ whenever $A f$ vanishes on $-N$, by applying the
hypothesis to $A^3 f$. Translation by any vector orthogonal to $N$ therefore
preserves $D$, since the change of phase is trivial on $-N$.

Let $S:P\times H\to Y$ be an orthogonal sum isomorphism for the pairings.
The coordinates `coord` translate $S$ by $s$. Suppose the pullback of $D$
in these coordinates and a distribution $R$ on $H$ satisfy `Boxes`.
Assume $N$ is closed, stable under nonzero scalars, and $S(0,y)\in N$
implies $y\in L$. Then $R$ satisfies `ConicTestVanishing` for $L$.

Indeed, for compact $C$ disjoint from $L$, take a ball indicator $K$ at
zero in $P$ with $S(\operatorname{supp}K\times C)$ disjoint from $N$ by
the tube lemma. Let $f$ indicate a coset of a fixed compact open subgroup
$M$ such that $p^\ell\operatorname{supp} f\subset C$. Put $b=a_n p^\ell$,
where $a_n\to 0$ and $p^\ell\to 0$. Use the product test
$$
   (A_P K)(b^{-1}u)\,(A_H f)(a_n^{-1}v).
$$
The second factor is supported in $a_n M^\perp$. It has a period ball of
radius $\epsilon |b|$ for one $\epsilon>0$ from the annihilator of $C$.
Thus the box comparison applies for all sufficiently large $n$, uniformly
in $\ell$ and the coset. By Haar uniqueness, Fubini and orthogonality,
a nonzero Fourier value of the transported test at $-S(u,v)$ forces both
factor transforms to be nonzero at $-u,-v$. Scaling and inversion then
give $bu\in\operatorname{supp} K$ and $a_n v\in\operatorname{supp} f$.
Hence $bS(u,v)\notin N$. This proves annihilation by $D$, and the integral
of the first factor is nonzero by inversion at zero and $K(0)=1$.
Cancelling that integral proves the required vanishing for $R$.
