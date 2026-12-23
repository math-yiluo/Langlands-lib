# Archimedean cancellation in the Jordan integral

Fix an infinite place $w$ of $F$. The continuous monoid map `jordanDilation` sends $z\in F_w$ to the adèle $D(z)$ with entry $z$ at $w$ and $1$ elsewhere. On units this gives the value of the single-place idèle. Let $B$ be the open unit ball in $F_w$.

For a complex function $f$ on $\mathbb A_F\times X$, `JordanArchCancellation` requires, for every $x$ with $x_w\ne 0$ and every $k\in X$, that $z\mapsto f(D(z)x,k)$ be integrable with integral zero for the chosen measure $\sigma$ on $F_w$. The intended measure is additive Haar. Define `jordanArchPrimitive` by
$$
\Psi(x,k)=-\int_B f(D(z)x,k)\,d\sigma(z).
$$
The motivation is to extend an integral with an exterior cutoff, such as the one obtained by varying a single coordinate of an idèle on the truncation boundary. Where $x_w\ne 0$, cancellation and the partition into $B$ and its complement give $\Psi(x,k)=\int_{B^c} f(D(z)x,k)\,d\sigma(z)$. In particular `jordanArchPrimitive_idele` gives this identity on idèles.

For $X$ first countable and $\sigma$ locally finite, the primitive of a continuous compactly supported test is continuous by domination on the ball by a global bound for the test. If $X$ is Hausdorff and cancellation holds, the primitive has compact support. Indeed, when $x_w=0$ the multipliers fix $x$, so a nonzero primitive requires $f(x,k)\ne 0$. Otherwise a nonzero exterior integral supplies $z$ of norm at least one with $f(D(z)x,k)\ne 0$. Acting back by $z^{-1}$ puts $(x,k)$ in the compact image of the closed unit ball times the support closure of $f$. The same image covers the first case using the multiplier $1$.
