# Central splitting for coinduction from a quotient

Fix a theta-stable parabolic $Q$ in an inner-type real reductive group, with $B$ the compact subgroup of the Levi. Let $p:W\to W_0$ be a surjection of small $(\mathfrak q,B)$-modules and take coinductions $C,C_0$ with counits $\varepsilon,\varepsilon_0$. Suppose $C_0$ has infinitesimal character $\chi$ and $z\in Z(U(\mathfrak g))$ satisfies $\chi(z)=1$. The separation hypothesis `KillsCovariantKernel` says that every left $\mathfrak q$-covariant linear map $U(\mathfrak g)\to W$ with image in $\ker p$ vanishes at $z$.

`thetaParabolicCoinductionQuotient` proves `ThetaParabolicCoinductionQuotientStatement`. The induced map $q:C\to C_0$ satisfying $\varepsilon_0q=p\varepsilon$ admits a section $j$ of $(\mathfrak g,B)$-modules with $jq$ equal to the action of $z$ on $C$.

This quotient version of the splitting in `ThetaParabolicCoinductionSplit` follows from `EnvelopingCentralLift.centralLift`. Apply it to $\varepsilon_0$ to obtain a unique Lie intertwiner $g:C_0\to W$ lifting the counit. Conjugating $g$ by any $k\in B$ preserves both defining properties, so uniqueness gives $B$-equivariance. Adjunction supplies $j$ with $\varepsilon j=g$ and proves $qj=1$ by comparison after the counit.

For $x\in C$, the map $u\mapsto(\varepsilon-gq)(ux)$ is covariant and takes values in $\ker p$. Evaluating at $z$ gives $\varepsilon(zx)=gq(zx)=gq(x)$. The central action intertwines the pair actions by inner type. Comparing it to $jq$ after the counit finishes the proof by adjunction.
