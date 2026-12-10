# Uniform contraction of the lifted compact kernel

Use a finite central cover with an ambient-regular minimal pair, a locally
compact Hausdorff second-countable covering group, and a locally compact
lifted contracting parabolic. Use the Borel structures on the covering group,
the opposite nilradical and the compact quotient. The lifted compact group carries Borel Haar
measure invariant on both sides. The compact Levi carries a Borel probability
measure invariant on both sides and acts continuously, unitarily and
irreducibly on a finite-dimensional complex Hilbert space.

For an induced section extending a localized seed on the compact group,
`coverNormalizedSplitKernel` integrates the compact restriction
\(k\mapsto F(a_s^{-1}k)\) of the left translate by \(a_s\) against the kernel
\(k\mapsto\langle w,u(xk^{-1})\rangle\) and divides by the modular split
scalar and the determinant-power mass. Here \(u\) is the input compact
section, \(x\) is its output argument and \(w\) is a vector in the inducing
space. The Hermitian product is linear in its second slot.

The theorem `exists_coverNormalizedSplitKernel_sub_le` takes a compact
parameter set and a continuous seed with nonzero value \(w\) at the identity.
It chooses a single positive determinant power with positive mass. With
\(z_\nu\) the exact vector mass of that power, the scalar
\(b_\nu=\langle w,z_\nu\rangle/\dim V\) is uniformly bounded away from
zero. On each smooth-along right Levi-covariant compact input \(u\), the
difference between the normalized kernel and \(b_\nu u\) is bounded in
supremum norm by
\[
A e^{-s\delta}\left(\|u\|_\infty+D\sum_j\|D_{X_j}u\|_\infty\right)
\qquad (s\ge0).
\]
All constants and compact directions are independent of the test, the
split time and the parameter.

`exists_coverNormalizedSplitKernel_sub_le_with_lower_bound` lets the user
prescribe a lower bound for the determinant power. It passes that bound
through the vector mass estimate before choosing the Schur normalization.

The first derivative bound at the identity applies at any compact basepoint
by left translation, and reversing the translation bounds the test with the
inverse compact coordinate. Averaging the kernel test along the Levi leaves
its compact pairing with the translated induced section unchanged. Applying
the exact vector mass estimate then gives the displayed error, using the
rank-one Schur identity for the leading pairing. The leading scalar is
bounded below because the vector mass lies within \(\|w\|/2\) of \(w\).
This is the compact operator estimate in a vector-valued extension of the
spherical contraction of Bernstein–Krötz, §12.1.4, Theorems 12.2 and 12.3.
[*Smooth Fréchet globalizations of Harish-Chandra modules*](https://arxiv.org/abs/0812.1684)
