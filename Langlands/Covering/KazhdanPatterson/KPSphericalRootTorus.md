# The simple-root torus factor

Write $S$ for the integral lift of the simple reflection and $u(x)$ for
the lifted upper transvection at adjacent indices $i,j$. Put
$y(x)=S^{-1}u(x)S$ and define $T(x)$ by

$$S^{-1}u(x)=u(x^{-1})T(x)y(x^{-1}).$$

These are `rootLower` and `rootTorus`. For $x\ne0$, the projection of $T(x)$
is diagonal with entries $-x^{-1},x$ at $i,j$ and ones elsewhere. The
calculation uses the elementary matrix factorization in
`PositiveIntertwiningSpherical` and the conjugation identity in
`KPSphericalRankOne`.

The proof of `rootTorus_scale` adapts `kpRankOneTorus_scale` to the abstract
spherical model. For $a$ above $\operatorname{diag}(d)$, conjugating the root
subgroups gives

$$T(d_i^{-1}d_jx)=(S^{-1}aS)^{-1}T(x)a.$$

`LatticeCommutesWithTorus` requires the lattice lifts to commute with every
element above a diagonal matrix. Under this hypothesis, specialize to
$a=t(e_j)$, use permutation equivariance, and commute this lattice lift past
$T(x)$. This gives `rootTorus_dilate`, the identity
$T(x)=t(e_i-e_j)T(\varpi^n x)$ for nonzero $x$.
