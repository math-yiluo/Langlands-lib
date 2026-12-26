# Unitary stabilizers and nilpotent dilation

`unitaryOrbit` uses the spectral norm on the quadratic field and the entrywise
supremum norm on matrices. The latter is submultiplicative by the ultrametric
inequality. The inclusion of the unitary group in the matrix algebra is an
embedding. Near one every matrix is invertible, so the single isometry
equation characterizes the image there.

Use conjugate transpose as anti-involution and the scalar coordinate of the
matrix trace as the $F$-linear trace. It is cyclic and invariant under the
anti-involution. The lemmas in `UnitaryLowerRankProof` supply separation of
the product pairing and the sign and invertibility of the Gram matrix.
The defining Lie equation and linearity of conjugation now allow application
of `traceStabilizerUnimodular`.

For the second conclusion, the trace vanishes on nilpotents. Every unipotent
matrix satisfying the isometry equation belongs to the group, since adding
one to a nilpotent gives a unit. Thus `skewConjugation` gives conjugators
for all square dilations. Substituting them in `traceModulus` yields the
ratio of Haar characters with the rational commutator rank as exponent.
