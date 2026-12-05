# Invariant subspaces for a definite unitary group and its differential

The Harris matrix model is defined for all \(n\in\mathbb N\). For \(n\geq 1\),
its distinguished group is \(U(n-1,1)\) with maximal compact subgroup
\(U(n-1)\times U(1)\). It is noncompact for \(n\geq 2\). This module works
with a definite group \(U(n)\), which is trivial at \(n=0\).
`definiteUnitaryMatrixHom` sends a unitary matrix to the corresponding
unitary point of the one-coordinate matrix algebra.

`IsUnitaryDifferential.lie_mem` differentiates the group invariance of a
subspace along skew-Hermitian exponentials. A functional vanishing on the
subspace has zero derivative along these curves when applied to a vector
of the subspace. Skew-Hermitian matrices span the complex matrix Lie
algebra, so the subspace is invariant under its action.

`IsUnitaryDifferential.group_mem` starts with a finite-dimensional subspace
invariant under the Lie algebra. For a functional vanishing on that
subspace, the matrix coefficients of a basis of the subspace satisfy a
homogeneous first-order linear differential equation along a
skew-Hermitian exponential. Their initial values vanish. The uniqueness
lemma `ComplexSphericalLieGroup.eq_zero_of_hasDerivAt_vecMul` makes the
coefficients vanish along the curve. Since every unitary matrix is such an
exponential, the subspace is group-invariant.

This comparison gives the irreducibility condition on the differential
of the coefficient type in the definite-place test in the proof of
Clozel's Proposition 4.11, equations (4.17) and (4.20), in
*Représentations galoisiennes associées aux représentations automorphes
autoduales de \(\mathrm{GL}(n)\)*, Publications mathématiques de l'IHÉS 73
(1991), pp. 129–130.
