# Square integrability from a zero-Levi chamber expansion

`ZeroLeviExpansionSquareIntegrabilityStatement` uses coefficient asymptotics to
deduce square integrability of a centre-finite, compact-bifinite function on a
zero Levi of inner type. The function has a normalized chamber expansion on a
minimal split component. The real parts of its active exponents are bounded on
the open chamber by a real form that is strictly negative on the nonzero closed
chamber.

The proof uses `chamberExpansionExponentComparison` to transfer the bound to
the leading exponents of the expansion supplied by coefficient asymptotics.
The split centre of the zero Levi is trivial, so the unitary central-character
hypothesis of the integrability criterion holds with the trivial character.
At \(p=2\), the criterion requires strict negativity whenever at least one
positive root is strictly positive on the chamber vector. This follows from
the bound and the fact that the vector is nonzero. The topological group
equivalence `ParabolicPair.zeroLeviZeroGroupEquiv` transfers the resulting
integrability to the full zero Levi with the given Haar measure.

The use of a strict exponent bound for square integrability is the step in
Langlands, *On the classification of irreducible representations of real
algebraic groups*, §4, following (4.14) on p. 76.
