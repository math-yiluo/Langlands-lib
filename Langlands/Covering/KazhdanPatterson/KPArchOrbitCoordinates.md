# The unipotent orbit of a regular complex diagonal

Let $d=\operatorname{diag}(a_i)$ have nonzero complex entries and let
$u(z)$ be upper unipotent with entries $z$ above the diagonal.
`orbitCoordinates` is the map $z\mapsto w$ determined by
$$u(w)=d^{-1}u(z)^{-1}d u(z).$$
Multiplication in upper entry coordinates, applied to
$(d^{-1}u(z)d)u(w)=u(z)$, gives
$$w_{ij}=(1-a_j/a_i)z_{ij}-\sum_{i<l<j}(a_l/a_i)z_{il}w_{lj}.$$
Induction on $j-i$ proves that the sum depends only on entries of
strictly smaller gap. For pairwise distinct $a_i$, dividing each $w_{ij}$
by its `orbitCoefficient` $1-a_j/a_i$ gives a triangular translation.
`orbitCoordinates_shear` proves that it preserves product Lebesgue measure
using `finiteTriangularTranslation`.

For continuous $F$ on $\mathrm{GL}_k(\mathbb C)$, `integral_upper_orbit`
then uses the complex coordinate dilation formula to give
$$\int F(du(z))\,dz=\left|\prod_{i<j}(1-a_j/a_i)\right|^2
\int F(u(z)^{-1}du(z))\,dz.$$
Here $du(z)$ inside $F$ means the matrix product $d\,u(z)$.
These are Bochner integral identities with the usual convention for
nonintegrable functions.

When $F$ is also left unitary invariant, `abelTransform_logModuli` identifies
the normalized Abel transform at $t_i=\log|a_i|$ with the right-hand side
multiplied by `abelCharacter` at $t$. This follows by writing $d$ as a
unitary phase diagonal times the positive real diagonal.
