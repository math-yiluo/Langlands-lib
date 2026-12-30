# No singular part in the Fourier transform of a regular orbital integral

`orbitDensityExtension` proves `OrbitDensityExtensionStatement` for a
connected reductive group over a characteristic-zero nonarchimedean local
field. Let $x$ be regular semisimple. For the pairing, self-dual measure
$dz$ and coherent orbital measures of the given kernel, suppose a locally
integrable function $\theta$ satisfies

$$
J(x,\widehat f)=\int f(z)\theta(z)\,dz
$$

whenever the Schwartz–Bruhat function $f$ is supported in the regular
locus. The same identity holds for every Schwartz–Bruhat function.

The proof applies `OrbitalTruncation.reduction` with three inputs.

* `cartanTruncation` controls integration over the group near $x$. It
  gives almost constant mass $m$ along bounded translates of the stabilizer
  and a cover by at most $A(n+1)^d m$ contributing double cosets at level $n$.
* `adjointOverlap` gives clopen sets $E_n$ containing the singular set.
  Almost every point is eventually outside them. The product of a double
  coset volume and the volume of the corresponding bounded adjoint overlap
  inside $E_n$ is at most $C\rho^n$ for $0<\rho<1$.
* `LieTrace.orbitalHowe` gives the finiteness used to make local constancy
  of the orbital integrals uniform near $x$ for the transformed cutoff tests.

In the reduction, averaging over this common neighborhood and using the
periods of the cutoffs allows the two estimates to be combined. After
normalizing by $m$, the bound for the singular contribution is a constant
times $(n+1)^d\rho^n$. Thus $J(x,\widehat{1_{E_n} f})$ tends to zero.
On the integral side $|f\theta|$ is integrable by compact support and local
integrability. Dominated convergence therefore gives the result by applying
the assumed identity to $f-1_{E_n} f$ and passing to the limit.
