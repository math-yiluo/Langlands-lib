# Fixed torus points modulo the centre

Let $G$ be an affine group scheme with a split pinning $P$ over an algebraically
closed field $k$. Write $T$ for its pinned torus and $f$ for the action on
$T(k)$ of an automorphism of the pinning. `FixedTorusFactorStatement` says that
for every $n>0$ and every $t\in T(k)$ fixed by $f$, there exists $u\in T(k)$
such that
$$
 t\left(\prod_{i=0}^{n-1} f^i(u)\right)^{-1}\in Z(G(k)),
$$
where we use the inclusion of the torus into $G$.

This is an intermediate lemma for the inclusion $T\cap Z_G(\eta)\subset I_\eta$
used by Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.4, p. 82, in the proof that (st2) implies (st1). The simple root
coordinates of $t$ are constant on each orbit. Taking one $n$th root per value
explains why the factorization works for every positive $n$. For the application
one takes a period, so the product itself is fixed and comes from a connected
family containing the identity. This statement concerns the factorization alone.
