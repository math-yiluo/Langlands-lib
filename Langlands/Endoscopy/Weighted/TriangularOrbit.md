# A triangularity criterion for a rational adjoint orbit

Work over a field $k$ of arbitrary characteristic. Let $G$ be affine and
locally of finite type, $H$ smooth affine, $j:H\to G$ a homomorphism and
$\chi:\mathbb G_m\to H$ a cocharacter. Denote by $\mathfrak h_i$ and
$\mathfrak g_m$ the adjoint weight spaces for $\chi$ and $j\circ\chi$.
The [weight-space convention](../../GroupScheme/Torus/Weights.md) uses the
power characters on all coefficient algebras. This keeps distinct integer
weights separate even over finite fields. `weightsFrom` is the sum
$F^n\mathfrak g=\sum_{m\ge n}\mathfrak g_m$ for the indicated cocharacter.

`TriangularOrbitStatement` concerns a subspace $V\subseteq\mathfrak g$
stable under $\mathrm{Ad}(j(H(k)))$ and $X\in V\cap\mathfrak g_d$.
For every $i>0$ and $y\in V\cap F^{d+i}\mathfrak g$ suppose there is
$z\in\mathfrak h_i$ with

$$y-[dj(z),X]\in F^{d+i+1}\mathfrak g.$$

Then for every $y\in V\cap F^{d+1}\mathfrak g$ there is a **rational** point
$u\in U_H(\chi)(k)$ with $\mathrm{Ad}(j(u))X=X+y$. Here $U_H(\chi)$ is
the dynamic subgroup contracted to the identity. No splitting of $H$ is
required. Stability is imposed on rational points, and the displayed
hypothesis is directly on the successive quotients of the filtration on $V$.
For a graded subspace, surjectivity onto $V\cap\mathfrak g_{d+i}$ suffices
by taking the first component of $y$.

This is an internal criterion for passing from the differential of an
orbit map to conjugacy. Its motivation comes from the [polynomial
coordinates on cyclic weight subgroups](../../GroupScheme/Rational/TorusWeightPolynomial.md)
and the [differential of the adjoint representation](../../GroupScheme/Lie/AdjointTangentBracket.md).
On the subgroup with weights at least $i$, the degree $i$ functions are
linear combinations of generators of that degree. Consequently rational
coordinates can realize the first correction $[dj(z),X]$. Repeating in
increasing weights motivates the stated orbit inclusion. In the application
to a graded nilpotent element one takes $d=2$ and $V$ a tame grade. The
criterion leaves the choice of $\chi$ and the differential hypothesis to
that application.
