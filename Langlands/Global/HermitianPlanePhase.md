# Quadratic phase series for a Hermitian space containing a hyperbolic plane

Let $D$ be a finite-dimensional simple rational algebra with involution $\theta$.
Let $P$ be the orthogonal sum of a diagonal block with symmetric unit entries
and a hyperbolic plane. For each symmetric rational unit $t$,
`adelicPlanePhase` applies the split adelic character to the regular trace of
$tP(x,x)$ at the real and finite adelic components.

Fix a rational basis $e$ of the extended space, the corresponding additive
measure $\mu =$ `planeHaar e`, and the Fourier transform determined by
`adelicPlanePairing`. For every $f$ which is Schwartz–Bruhat in the row
coordinates of $e$, `quadraticPhaseSeries_adelicPlane_fourier` proves invariance
under Fourier transformation of

$$
f(0) + \int f(x)\,d\mu(x) + \sum_t \int f(x)\,q_t(x)^{-1}\,d\mu(x),
$$

where $q_t$ denotes the phase. This equality uses Lean's `tsum` convention.
It makes no summability assertion for the series over $t$.

The proof extends the calculation in `HermitianFrameFourier` from one diagonal
entry to a finite family. Right multiplication by $t$ in every coordinate
permutes the rational lattice, so `measurePreserving_of_latticePermutation`
shows that it preserves $\mu$. Cyclicity of the regular trace identifies the
polar term at $(x,y)$ with the fixed pairing at $(x,yt)$. The same calculation
shows $q_{-t^{-1}}(xt)=q_t(x)^{-1}$. The phases are trivial on the lattice by
base change of the regular trace. These identities supply the change of
variables in `quadraticPhaseSeries_fourier`. The other inputs follow from
`planeFourier_properties`, `hasPhasePoisson_plane`, the lattice sum bound
`summable_planeVectorLattice`, and the duality properties of `adelicPlanePairing`.
