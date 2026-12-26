# Proof of the lift in the presentation model

`maximalTorus` uses Kaletha, arXiv:2209.14357v2, Constructions 2.3.1, 2.3.3 and 2.7.1. We carry out descent on the preimage of the maximal torus in the presentation. Write $U,R,S,T$ for the four groups of torus points as in `MaximalTorus`.

On $R_\infty$ the first map is the torus lift of $r$ followed by change of kernel along the dual of pullback by $p$. For the second, lift $t$, pass to the hypercocycle family, pair with $j$ on the base and take the presentation quotient. This is continuous by the pullback topology and continuity of the quotient map. Finally restrict the kernel to central pairs. The kernel maps agree by $cX_*(t)=pX_*(r)$, evaluated on every two-cocycle. The two maps lie over $r$ and $dr$.

For a point of $\ker r$, write it as $i(u)$ and lift $u$ to $y\in U_\infty$. Its image in $R_\infty$ maps to the identity through $S_\infty$. Indeed $ri=1$ and $X_*(r)X_*(i)=0$, so both coordinates of every pulled back bounded pair are trivial.

For the other map, let $v$ denote the resulting element of the full torus family over $ti(u)$. The ratio $v\sigma(u)^{-1}$ belongs to its kernel, say it is the image of $k$. In the presentation, multiplication by the relation $(\sigma(u)^{-1},P.\mathrm{row}.\mathrm{inl}(u))$ shows that the class of $(v,j(i(u)))$ is also the image of $k$.

To evaluate $k$ on a central pair $(z,1)$, lift the pullback of $z$ to a bounded pair on $T$. Its restriction along $ti$ has trivial differential because $cf=0$. The resulting ordinary cocycle on $U$ is precisely `correctedCocycle` for this family index, since $X_*(t)X_*(i)=f$ and the correction is $1$. The evaluation condition defining $y$ and the formula for $\sigma$ now give equal values on the family pair. Thus $k(z,1)=1$ for every $z$ and the second map also kills this lift of $i(u)$.

`dualPullbackExact`, `presentation` and `compactPushoutAt` give the topologically exact rows used by `torusDescentAt`. Its agreement hypothesis has just been verified with common kernel value $1$. The result gives the unique continuous cartesian lift with the stated formula.
