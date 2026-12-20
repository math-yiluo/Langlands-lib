# Shrinking orbit patches via the strict differential

`Langlands.Endoscopy.Tempered.orbitPatchLift` proves `OrbitPatchLiftStatement`. This local lemma is motivated by the comparison of regular nilpotent coefficients in [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3). Given a local section continuous at $x$ and compact open additive subgroups satisfying $d^{-1}(sB)=sL+\ker d$ for every $s\ne 0$, the conclusion is that along any sequence $t_n\to 0$ of nonzero scalars, eventually

$$
(G\cdot x)\cap(x+t_n B)=\{e(w)^{-1}\cdot x:w\in t_n L\}.
$$

Write $f(m)=e(m)^{-1}\cdot x-x$. In the normed algebra the orbit map has the local expression $\exp(-i(m))\,i(x)\exp(i(m))$. The exponential series has positive radius, so the two exponential factors are inverses near zero. The product rule and the embedding $i$ give strict differential $d$ at zero. For $z$ in the source of $e$ with $dz=0$, the exponential commutes with $i(x)$ and $f(z)=0$.

Choose a continuous linear map $c$ with $dcd=d$ by splitting the range inclusion and the surjection onto the range. Compare $m$ with $z=m-cdm$. Both lie near zero when $m$ is small. The strict derivative estimate for this pair of points and the bound on the operator norm of $c$ yield, for any $\varepsilon>0$ and all sufficiently small $m$,

$$
\|f(m)-dm\|\leq \varepsilon\|dm\|.
$$

Choose $r>0$ with the open ball of radius $r$ about zero contained in $B$, and a bound $C$ on the norms in $B$. Take $\varepsilon=\min(1/2,r/(2(C+1)))$. If $dm\in sB$ then $\|s^{-1}(f(m)-dm)\|\leq\varepsilon C<r$. If $f(m)\in sB$ then $\|dm\|\leq 2\|f(m)\|$ by the estimate, so the same difference has norm at most $2\varepsilon C<r$. Thus $f(m)\in sB$ precisely when $dm\in sB$, simultaneously for all nonzero $s$.

Compactness puts $t_n B$ and $t_n L$ inside any prescribed neighborhoods of zero for all large $n$. For a point $g^{-1}\cdot x$ in the shrinking cell, the local section followed by inversion and the inverse chart gives a small $m$ with $e(m)^{-1}\cdot x=g^{-1}\cdot x$. The preceding equivalence and the differential lattice identity give $m=z+u$ with $dz=0$ and $u\in t_nL$. Apply `exponentialFactor` with the zero projection. In its neighborhood $V$ the chart sends $z+t_n L$ onto $e(z)e(t_n L)$ whenever $z\in V$ and $t_n L\subseteq V$. Taking $m,u$ in a neighborhood $W$ with $W-W\subseteq V$ ensures $z\in V$. Thus $e(m)=e(z)e(w)$ for some $w\in t_nL$. The factor $e(z)^{-1}$ fixes $x$. Conversely, every $m\in t_nL$ is eventually small enough for the differential lattice identity and the equivalence to give $f(m)\in t_nB$.
