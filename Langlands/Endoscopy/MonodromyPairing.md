# The two monodromy quotients

This is a linear algebra step toward the ordinary gamma identity used in the proof of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Lemma 1.7.3, p. 26. Their argument uses the correspondence for general linear groups. The calculation here derives a determinant identity directly from the quotient correction of `Langlands.LocalFactor.WeilDeligne` (Tate, *Number theoretic background*, §4.1.6, p. 21).

Let $A=(V,\rho,N)$ be a Weil–Deligne pair over a field $K$ with $\rho(g)N\rho(g)^{-1}=\nu(g)N$. Let $I$ be normal with $\nu|_I=1$. Write $Q(A)=V^I/(\ker N)^I$. The map `monodromyEmbedding` sends $[x]$ to $Nx\in V^I$, with trivial kernel by construction. Define `quotientPairing` by
\[
 Q(A^\vee)\times Q(A)\longrightarrow K,\qquad ([\ell],[x])\longmapsto\ell(Nx).
\]
The dual monodromy is $-N^t$, so the value descends in both arguments.

Suppose $K$ has characteristic zero and $\rho(I)$ is finite. Restriction $(V^*)^I\to(V^I)^*$ is an isomorphism by `invariantsDualRestriction_bijective`. If the pairing vanishes for every $x$, then $-N^t\ell$ restricts to zero on $V^I$, so this invariant functional is zero and $[\ell]=0$. Conversely, any functional on $Q(A)$ extends along the embedding to $V^I$ and therefore comes from an invariant functional. This proves that `quotientDualEquiv` is a linear equivalence.

For $B=\rho_Q(g)$ the covariance law gives $\rho(g)^{-1}N=\nu(g)^{-1}N\rho(g)^{-1}$. Thus `quotientDualEquiv_conj` identifies the action $B'$ on $Q(A^\vee)$ with the transpose of $\nu(g)^{-1}B^{-1}$. For $z\in K^\times$ the factorization $1-zB=(-zB)(1-z^{-1}B^{-1})$ yields `quotient_euler_reflection`,
\[
 \det(1-zB)=\det(-zB)\det(1-\nu(g)z^{-1}B').
\]
At geometric Frobenius with $\nu(g)=q^{-1}$ and $z=q^{-s}$, the second variable is $q^{-(1-s)}$. The first determinant on the right is exactly `quotientCorrectionValue` coerced to $K$.
