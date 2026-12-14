# Local parameters on the automorphic Hilbert space

Given a subspace $X$ of the KP automorphic Hilbert space and an array of local
corner tests, `kpLocalSphericalParameter` chooses a tuple of eigenvalues whose
standard Hecke scalars give the action of the tests on level-fixed vectors of
$X$. The field used for the standard coordinates is specified separately. The
definition assigns the all-ones tuple if no such parameter exists. If there are
no nonzero fixed vectors, every tuple satisfies the action condition.

Suppose $X$ has a nonzero fixed vector and is isotypic for a smooth admissible
local model whose fixed space is a line. Suppose also that the initial test is
the corner unit and the last test is invertible. `kpLocalSphericalParameter_eq`
identifies this parameter with the tuple reconstructed from the model's corner
character. Indeed, `IsKPL2RightTranslationIsotypic.heckeOperator_scalar` gives
the scalar equations on $X$ for the tuple reconstructed from the model. Compare
the two systems on a nonzero fixed vector. Cancellation gives equality of the
standard coordinates and hence equality of the tuples. Thus any such realization
gives the same answer. The bounds and adjoint actions for unitarizable models
and inversion-invariant Haar measures follow from `kpSphericalTestParameter_letters`.

Even without admissibility or the line hypothesis, a nonzero fixed vector in $X$
forces a nonzero fixed space in any smooth isotypic model. Otherwise the corner
unit acts by zero there and therefore on the ambient fixed vector, whereas the
normalized subgroup average fixes that vector.
