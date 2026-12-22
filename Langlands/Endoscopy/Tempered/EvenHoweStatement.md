# Local Fourier bounds for even special orthogonal characters

`EvenHoweStatement` concerns the determinant-one isometries `evenPoints m d`
over a characteristic-zero nonarchimedean local field \(F\), with their
adjoint action on the Lie algebra \(Y\). It uses an exponential chart
taking zero to one and an invariant nondegenerate symmetric bilinear
form. Fix a unitary additive character, an additive Haar measure on
\(Y\) with the module topology, and a Haar measure on the group invariant
also under right translation.

For an irreducible admissible representation take a distribution \(Q\)
on \(Y\) giving the character on all group tests transported through
the chart, by evaluation on the corresponding Fourier transforms. For
\(t_k\in F^\times\) tending to zero form the distributions
\(R_k=\mathrm{dilateDistribution}(t_k^2,Q)\). Assume eventual conjugation
invariance on each lattice level, uniformly on each compact set of
acting elements.

Then every test vanishing on the nilpotent cone is killed by \(R_k\)
for all sufficiently large \(k\), with the threshold allowed to depend
on the test. At some compact open additive subgroup, the restrictions
to tests invariant by this subgroup eventually lie in one finite-dimensional
subspace of their dual.

This specializes the bounds of `LocalHoweStatement` for the character
expansion used in AGIKMS Appendix D.4, pp. 188–189. It combines conic
vanishing with shell descent using the orthogonal weight filtration
and averaging in tangent directions.
