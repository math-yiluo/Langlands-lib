# Local Fourier bounds for unitary characters

`UnitaryHoweStatement` concerns the unitary group of the signed
antidiagonal over a quadratic extension of a characteristic-zero
nonarchimedean local field \(F\). Give its Lie algebra \(Y\) the module
topology and use the adjoint action. Fix an exponential chart taking zero
to one, a nondegenerate symmetric invariant bilinear form, a unitary
additive character and an additive Haar measure on \(Y\). On the group
use a Haar measure invariant also under right translation.

Let \(Q\) be any distribution whose evaluation on the corresponding
Fourier transform of every test transported through the chart equals
the character of an irreducible admissible representation on the
matching group test. For \(t_k\in F^\times\) tending to zero put
\(R_k=\mathrm{dilateDistribution}(t_k^2,Q)\). Assume eventual invariance
under conjugation on tests of each fixed lattice level, uniformly on
each compact set of acting elements.

Then \(R_k\) eventually kills each test vanishing on the nilpotent cone.
For some compact open additive subgroup the restrictions to tests
invariant by that subgroup eventually belong to a common finite-dimensional
subspace of the dual.

These are the bounds in `LocalHoweStatement` for the character expansion
used in AGIKMS Appendix D.4, pp. 188–189. The first comes from conic
vanishing and descent, the second from descent using contraction by the
unitary split torus and averaging along nilpotent orbits.
