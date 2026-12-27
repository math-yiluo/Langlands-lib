# Rational realization of a torus using a regular Lie algebra orbit

Write $j:B_K\to H_K$ for the pinned torus inclusion and $f:S_K\to B_K$ for the given identification. For each $\sigma$ let $w_\sigma=\sigma(f)\circ f^{-1}$, realized by conjugation by a point $n_\sigma$ of $H(K)$.

`exists_regular` pulls the roots of $B_K$ back along $f$. They remain nonzero, so `pairTorusCoordinates` gives an equivariant additive form on the character lattice of $S_K$ avoiding their kernels. Pulling this form back to the character lattice of $B_K$ gives the coordinates of a tangent vector $t$ by `exists_coord`. Its image $v$ in the Lie algebra of $H$ over $K$ has nonzero root differentials.

`twist_target` checks that the differential of $w_\sigma$ takes $t$ to its Galois conjugate. It tests the equality on all characters and uses compatibility of Galois transport with character pullback. Differentiating the given comparison then gives

$$\operatorname{Ad}(n_\sigma)v=\sigma(v).$$

Hence the geometric orbit of $v$ is stable, with the inverse points giving the conjugacies in `quasiSplitRegularLieOrbitRational`. That theorem and invariance of a scalar-extended rational Lie vector give $g$ for which $\operatorname{Ad}(g)v$ is fixed.

Consequently $g^{-1}\sigma(g)n_\sigma$ fixes $v$. In `centralizes`, nonvanishing of the root differentials makes the discriminant a unit, so `toralCentralizer` puts a stabilizing point in the torus. As the torus is commutative, the stabilizing point acts trivially on the whole inclusion $j$. Thus

$$\operatorname{Int}(\sigma(g))\circ j\circ\sigma(f)=\operatorname{Int}(g)\circ j\circ f.$$

`transported_embedding` expresses this invariance using the canonical descent isomorphisms. The source is affine because it is a torus. `Descent.GaloisHom.exists_hom` now gives a homomorphism over $F$ with the required base extension.
