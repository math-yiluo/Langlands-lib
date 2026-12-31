# Joint Fourier densities of normalized orbital integrals

`Langlands.Endoscopy.LieKernel.density` proves
[`DensityStatement`](Density.md) by applying
[`DensityReduction.densityReduction`](DensityReductionProof.md) to three
theorems in the same universe. Fix kernel data $P$ with coherent measures.
Write $J(X,f)$ for `P.J`, $\widehat f$ for `P.hat` applied to $f$, and
$dZ$ for the self-dual measure `P.dx`.

For each regular $X$, [`orbitDensity`](OrbitDensityProof.md) gives an
invariant density for $f\mapsto J(X,\widehat f)$, locally constant at regular
points and zero elsewhere. The reduction chooses one such density per orbit
consisting of regular points and puts $d(X,\cdot)=0$ on the other orbits.
By [`OrbitalsProof.orbitals`](OrbitalsProof.md), the orbital integrals
converge and are invariant in $X$. On an orbit containing a nonregular
point they vanish, since they vanish at that point by definition. Thus
$d$ is invariant independently in $X$ and $Z$, and for every regular $X$
and every Schwartz–Bruhat test $f$ the integral
$$
  J(X,\widehat f)=\int f(Z)d(X,Z)\,dZ
$$
converges absolutely.

For a compact set $K$ and a compact open additive subgroup $r$,
[`LieTrace.orbitalHowe`](../LieTrace/OrbitalHoweProof.md) gives finite
dimensionality of the span of the orbital integrals for $X\in K$ restricted
to tests invariant under translation by $r^\perp$. These include the Fourier
transforms of tests supported in $r$. By uniqueness of the locally constant
representatives on the regular locus and vanishing elsewhere, the reduction
obtains a pointwise expansion on $K\times r$,
$$
  d(X,Z)=\sum_i J(X,f_i)\,d(Y_i,Z).
$$
Taking $K$ and $r$ to be neighbourhoods of the two coordinates proves joint
local constancy at regular pairs. Each coefficient is locally constant there
in $X$ by `OrbitalsProof.orbitals`, and each density is locally constant in $Z$.

For a compact set $L$ in the second variable, choose $r$ containing $L$.
Put $\ell(W)=\max(1,-\log |D^G(W)|)$ with the residue-normalized absolute
value. For regular $X\in K$ and $Z\in L$, the coefficients are bounded by
constants $a_i$ by `OrbitalsProof.orbitals`. The single-orbit bounds give
$$
  |D^G(Z)|^{1/2}\,|d(X,Z)|
   \le \sum_i a_i c_i\,\ell(Z)^{n_i}
   \le \left(1+\sum_i a_i c_i\right)\ell(X)^N\ell(Z)^N,
  \qquad N=\sum_i n_i.
$$
The last inequality uses $\ell\ge 1$. This gives the required common
exponent on each compact product.
