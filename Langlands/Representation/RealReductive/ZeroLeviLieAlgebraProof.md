# Proof of the zero Levi Lie algebra comparison

The exponential characterization of the Lie algebra identifies the Lie
algebra of `P.leviGroup` with the ambient centralizer `P.leviLie`.
Differentiating the commutation of each one-parameter subgroup with the split
component gives the centralizer condition. Conversely, `P.leviExp`
exponentiates vectors in the centralizer inside the Levi group. A vector
belongs to the Lie split component of `P.leviGroup` exactly when it belongs
to `P.splitPart`, by the defining property of the parabolic pair.

The character-square definitions identify the Lie algebra of `P.zeroLevi`
with `P.leviGroup.lieZeroGroup` inside that centralizer. The positive
trace-form orthogonal complement of the split component lies in this
subspace by the trace formula for continuous real characters.
Conversely, subtract the split projection from a vector in the subspace.
The difference lies in the orthogonal complement, so the projection
also belongs to the subspace. The intersection of the split component
with the zero Levi at the group level makes this projection zero.

On a self-adjoint split vector, the symmetrized positive trace form is
twice the ordinary trace pairing. The equality uses an orthonormal basis
in which left multiplication by the involution of an element is
represented by the transpose matrix. The two forms therefore give the
same orthogonality condition used in `P.zeroLeviLieAlgebra`. This proves
`ZeroLeviLieAlgebraStatement`, the ambient formulation of the identity in
Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter V,
§5, printed p. 133.
