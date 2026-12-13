# Induction on twisted coefficient traces

This is a finite-dimensional reduction for the Lefschetz construction of Labesse, Proposition 12 (1991, pp. 615–616). It permits coefficients on which the Casimir has more than one eigenvalue.

Induct on the complex dimension of the coefficient. In dimension zero the trace vanishes. Otherwise `exists_twistedCasimir_subspace` gives a nonzero invariant subspace preserved by the intertwiner, on which the Casimir acts by a scalar. The character required in the scalar case comes from `exists_character_of_scalarCasimir`.

Realize the quotient on the orthogonal complement of this subspace. The two compressions of the intertwiner are again involutive intertwiners for the restricted and quotient representations. The diagonal blocks of the twisted action are exactly these two twisted actions, by invariance of the subspace and equivariance of the quotient projection. The orthogonal compression trace identity, converted to finite-dimensional linear traces, therefore expresses the original trace function as a sum. The scalar hypothesis handles the first term. The quotient has smaller dimension and the induction hypothesis handles the second term.
