# The two actions of a skew triple

`skewGrading` constructs $h,f$ by `skewTriple` applied with transpose and
the matrix trace. Transpose reverses products and is an involution, and
the trace is symmetric, vanishes on nilpotent matrices and pairs
nondegenerately, so the hypotheses of `skewTriple` hold. Transport the
triple by the algebra equivalence between matrices and endomorphisms of
the defining space. Then `sl2Weights` gives the direct sum decomposition
and `Sl2Weights.raise` gives the action of $x$ on it. Evaluating
$h^t b+b h=0$ between weight vectors of weights $i,j$ gives
$(i+j)u^t b v=0$, which proves the orthogonality assertion.

For the lifting assertion use the Lie subalgebra of skew matrices
(`skewAdjointMatricesLieSubalgebra` of Mathlib). The adjoint
representation preserves the triple relations. The adjoint of $x$ is
nilpotent by restriction from the full matrix algebra. Apply the
surjectivity in `sl2Weights` to $j-2\ge-1$. Membership in the image of
the weight $j-2$ space gives the required skew preimage with both
commutator equations.
