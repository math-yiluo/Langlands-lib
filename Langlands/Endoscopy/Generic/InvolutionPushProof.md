# Proof of the normalized twisted pushforward

`involutionPush` proves [`InvolutionPushStatement`](InvolutionPush.md) in
the universes of the statement. It combines `involutionExponential`
([`InvolutionExponentialProof`](InvolutionExponentialProof.md)),
`spectralNeighborhood`, `involutionDescent` and
`Tempered.exponentialHaar`.

**Linear algebra of the split coordinates.** Write $i(m,t)$ for the split
coordinates. Applying $\sigma i(m,t)=-i(-m,t)$ twice proves that $\sigma$
is involutive. The equation $\sigma i(m,t)=i(m,t)$ says $i(m,-t)=i(m,t)$,
which is equivalent to $t=0$ by injectivity of $i$ and additive torsion
freeness of $T$. Thus the kernel of $\sigma-1$ is the range of the
injection $m\mapsto i(m,0)$, and its dimension is $\dim_F M$; this is the
exponent in the fiber factor $\delta$. Since $\rho\circ\theta=\sigma\circ
\rho\circ(\cdot)^{-1}$ and $\rho$ is an embedding, $\theta$ is continuous,
and involutivity of $\sigma$ together with injectivity of $\rho$ makes
$\theta$ involutive.

**The neighborhood and the charts.** Equip the algebraic closure $K$ of $F$
with the spectral norm, an ultrametric norm extending that of $F$. Apply
`spectralNeighborhood` to the continuous matrix representation of $H$ given
by left multiplication by $\rho(\iota(h))$ on $A$ in a basis, with bound
$\lVert 2\rVert$. This yields a clopen conjugation-invariant identity
neighborhood $V$ on which the characteristic roots satisfy the root bound
required by `involutionDescent`. Apply `involutionExponential` to obtain the
ambient chart $e$ and take its fixed chart $f$ with target in $V$.

**Haar normalization.** The linear realization $t\mapsto i(0,t)$ of $T$ in
$A$ is a topological embedding, since the second component of $i^{-1}$ is a
continuous left inverse, and $\rho(\iota(f(v)))=\exp(i(0,v))$ on the source
of $f$. Hence `Tempered.exponentialHaar`, applied to $\nu$, $dT$ and the
chart $f$, gives a positive rescaling $c$ of $\nu$ and a neighborhood $W$
of zero in $T$ on which $f$ carries compact open sets to sets of the same
$c\nu$-volume as their $dT$-volume. For any sequence $t_n\to0$ of nonzero
scalars, $t_nZ$ eventually lies in $W$ because the compact set $Z$ is
bounded. Each such set is open and compact since multiplication by a
nonzero scalar is a homeomorphism, so the volume comparison applies to it.

**Descent and the test.** Apply `involutionDescent` to $\mu$ and the
two-sided Haar measure $c\nu$, with the neighborhood $V$ and its spectral
bound, to obtain the twisted pushforward $P$ and the fiber formula with the
same rescaling. Rewriting the dimension of $\ker(\sigma-1)$ as $\dim_F M$
gives the factor $\delta$ of the statement. Finally, take a compact open
neighborhood of the identity of $G$; its characteristic function has nonzero
$\mu$-integral, and dividing it by that integral gives the test $u$ with
integral one.
