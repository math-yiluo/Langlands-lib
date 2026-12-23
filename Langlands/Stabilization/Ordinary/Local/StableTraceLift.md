# A common linear choice of ordinary and stable regular lifts

`StableTraceLiftStatement` strengthens the regular lifting argument of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.2, pp. 261–262, for the ordinary and stable quotients at a finite place. The motivation is to pass between regular arguments and stable germs as in Arthur, *A stable trace formula III*, §3, (3.5)–(3.7). The simultaneous linear choice and interpolation of finitely many tests are consequences of the local span identities.

Take local test data for rational Levi embeddings at a finite place of a number field, with convergent coherent measures and representatives for stable summation. Write $A,B$ for the ordinary and stable orbital spaces. There is a transfer $T$ realizing `stableRows` that sends the ordinary class of each test to its stable class. Let $S=(\ker T)^\perp$ in the ordinary dual. Thus stability means annihilating every globally unstable test.

Use the trace parameter $p$ of any family of algebraic matrix representations trivial on the prescribed central subgroup. Let $L$ be the pullback of the neighborhood filter of $c$ by $p$, and $D$ the annihilator of ordinary tests vanishing along $L$. Assume the local ordinary test quotient at $L$ is finite dimensional. The statement concerns support at this trace fiber, without assuming that traces separate semisimple classes.

Fix an ordinary germ $g$, a set $U\in L$, and a finite set $E$ of ordinary tests in the quotient. There is a neighborhood $V$ of $c$ with $p^{-1}V\subseteq U$. Let $W$ be the points of $p^{-1}V$ strongly regular in the ambient group, and write $R_A(W),R_B(W)$ for the respective spans of evaluations there. Then

$$
g(R_A(W)\cap S)=D\cap S.
$$

Moreover there is a single linear map $\sigma:D\to A^*$ with $\sigma\delta\in R_A(W)$ and $g(\sigma\delta)=\delta$ for all $\delta\in D$. Its values agree with $\delta$ on every test in $E$. We have $\delta\in S$ if and only if $\sigma\delta\in S$, and in that case $\sigma\delta\in T^*R_B(W)$. The section can depend on the germ, neighborhood and finite test family.
