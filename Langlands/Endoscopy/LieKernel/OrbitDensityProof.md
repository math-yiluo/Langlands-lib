# Fourier density of a regular orbital integral

`Langlands.Endoscopy.LieKernel.orbitDensity` proves `OrbitDensityStatement` by
applying `OrbitDensityReduction.orbitDensityReduction`. Fix a regular point
$x$ and kernel data $P$ with coherent measures. Write $R$ for the regular
locus and $D$ for the Lie algebra discriminant.

`OrbitRegularDensityProof.orbitRegularDensity` gives an invariant function
$\theta$ that vanishes off $R$ and is locally constant at each point of $R$.
For every Schwartz–Bruhat function $f$ supported in $R$ it gives
$$
  P.J(x,\widehat f)=\int f(z)\theta(z)\,dP.dx(z).
$$
Here the Fourier transform is `P.hat` and the measure is the self-dual
measure `P.dx`.

`orbitDensityBound` applies to this same $\theta$ using local constancy and
the identity for tests supported in $R$. On each compact neighbourhood it
gives $c>0$ and $n\in\mathbb N$ such that on its regular part
$$
  \|\theta(z)\| \le c\,\frac{\max(1,-\log |D(z)|)^n}{|D(z)|^{1/2}}.
$$
Division is valid there because the discriminant factor is positive.
Extend the majorant by zero off $R$, where $\theta$ also vanishes.
`discriminantIntegrability` gives integrability of this majorant on the
compact neighbourhood. By `RegularLocusProof.regularLocus`, $R$ is open and
has full Haar measure. Local constancy there gives almost everywhere strong
measurability of $\theta$ for `P.dx`. The domination thus proves local
integrability on the entire Lie algebra.

Every Schwartz–Bruhat function is continuous with compact support, so
$f\theta$ is absolutely integrable. To obtain the identity for tests that
meet the singular set, the reduction applies `orbitDensityExtension` to
the locally integrable $\theta$ and the identity on $R$-supported tests.
This step rules out a residual distribution supported on the singular set.
The same function retains its invariance and its bound on every compact set.
