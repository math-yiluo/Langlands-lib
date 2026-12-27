# Recovering transfer coefficients from ordinary kernel comparison

`OrdinaryRigidityStatement` is a consequence of the ordinary Lie algebra
kernel comparison used to study the transfer test in AGIKMS, *Local
Intertwining Relations and Co-tempered A-packets of Classical Groups*,
Appendix D.3. It isolates the independence of representatives needed when
the test is integrated in different torus charts.

Let $F$ be a nonarchimedean local field of characteristic zero with algebraic
closure $K$. Let $G,H$ be affine group schemes locally of finite type over
$F$. Fix ordinary data $D$, a unitary additive character of $F$ and kernels
$P,Q$ for $G,H$ with this character. Assume `P.IsKernel`, the identity
`OrdinaryComparison K D P Q` for every choice of representatives, and
regularity of every source image of every row.

Let $y,y'$ be two rows stably conjugate over $K$. For any rational orbit
transversals $X,X'$ in their respective source fibres, and every
Schwartz–Bruhat test $f$ on $\mathfrak g(F)$, one has

$$
\sum_i\Delta(y,X_i)J_P(X_i,f)
  =\sum_j\Delta(y',X'_j)J_P(X'_j,f).
$$

For each source image $x$ of $y$, there exists $g\in G(F)$ with
$\operatorname{Ad}(g)x$ an image of $y'$. Every such $g$ satisfies
$\Delta(y',\operatorname{Ad}(g)x)=\Delta(y,x)$. Thus the comparison recovers
the rational orbits and coefficients. To conclude that $x$ itself belongs
to the second fibre, one also needs that fibre to be closed under rational
conjugation.
