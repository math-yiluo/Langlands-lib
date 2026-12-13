# Quadratic cutoff estimates from dominated convergence

For a smooth level $q$, smooth profile $g$ and real test $f$, `quadraticLevelCutoffTest` is $f(x)g(nq(x))/n$ for positive integers $n$, with zero value for $n=0$. This normalization keeps the test equal to $q f$ near the zero set when the profile equals the identity near zero.

This extends the argument of `QuadraticLevelCutoff` to distributions $S$ satisfying `HasDominatedTestConvergence` for a measure under which $q$ is almost everywhere nonzero. For compactly supported $g$, the unnormalized tests are bounded by a constant times $|f|$ and eventually vanish wherever $q$ is nonzero. Their pairings therefore tend to zero.

Take $q(x)=B(Px,x)$ for a symmetric nondegenerate form $B$ and a self-adjoint idempotent $P$. The Laplacian product formula applied to the normalized test gives the sum of three terms with profiles $g$, $g'$ and $t g''(t)$. The corresponding tests are $\Box f/n$, $4 df_x(Px)+2\operatorname{tr}(P)f$, and $4 f$. All three pairings tend to zero by the preceding estimate and the convergence of $1/n$ to zero.

If $(\Box-z)S$ vanishes off the zero level, choose $g(t)=t\psi(t)$ for a compactly supported smooth bump equal to one near zero. The defect takes the same value on the normalized test and on $q f$ for every positive $n$. Passing to the limit proves $q(\Box-z)S=0$, hence also vanishing after the raising operator $-q/4$.
