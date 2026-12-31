# Proof of the change of parameter formula

Given a smooth group \(E/A\) representing the framed classes,
`rigidifiedParameterChange` constructs a representation with group
\(E\times_A T\) for **every** \(T\to A\). The curve \(X/B\) and the
coefficient group \(J/C\) are fixed. The construction uses the axioms
of `RigidifiedRepresentation` and the pullback property on points.

`RigidifiedParameterChange.Datum` records the curve of a test over
the coefficient scheme, its mark, and its projection to the test.
Maps over the coefficient scheme into this curve are determined
by their composites with the projection. Indeed, their projections
to \(X\) are fixed as well, so the pullback property gives uniqueness.

`test_test` identifies the data for a test over the new parameter
scheme with those for the composite test over the original scheme.
The proof uses functoriality of pullback on the slice category and
associativity of the parameter and marking maps. Transport across
this equality preserves thinness and contracted products. The lemma
`Datum.change_pull` uses uniqueness of the curve maps to check that
transport also commutes with restriction on isomorphism classes.

`points` composes the resulting equivalence on framed classes with
the original representation and the inverse of `baseChangePointsEquiv`.
Naturality gives the presheaf isomorphism. Multiplicativity of this
last equivalence gives the required product law for the pulled-back
group. Its smoothness follows by base change. The resulting `model`
has exactly the desired group, proving `rigidifiedParameterChange`.
