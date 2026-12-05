# Regular families of determinant-twisted induced traces

Fix a standard Levi of \(GL_n(E)\), a family of complex block representations \(R_i\),
a smooth normalizing character \(\delta\) of the Levi, and a character \(\chi\) of
\(E^\times\) with \(\chi\circ\det\) of open kernel. For each block, take an isomorphism
\(A_i:(\chi\circ\det)\otimes R_i\simeq R_i\). The tensor product of the \(A_i\) satisfies
the twisting relation on the Levi. The proof checks the relation on pure tensors and
uses the determinant product formula. Scalar twists of the Levi representation
preserve that relation.

`characterFamilyTrace` uses the induced character-twisting isomorphism on the induction
of each unramified twist of the normalized Levi tensor product. For admissible blocks,
`characterFamilyTrace_regular` evaluates this distribution at a fixed test function and
expresses the result as a Laurent polynomial. Its coefficients come from
`exists_inducedCharacterTwistedDistribution_coefficients`. The monomial exponents are
the determinant orders supplied by `leviUnramifiedExponent`, with orders added when
blocks share a parameter.

For an ordered tempered Langlands datum over a \(p\)-adic field,
`exists_standardCharacterTrace_eq_familyTrace` evaluates the family at
`realPowerParameter T (t.exponent i)` for each block. Here the normalizing character is
the Levi half modulus. The proof distributes the unramified twist across the tensor
product and identifies each block character with its real determinant power. Induction
carries this identification to an equivalence with the standard module. Conjugating
the family operator along that equivalence gives the standard-module twisting
isomorphism with the same trace.

This specializes the induction and Laurent expansion of `TwistedCharacter.InducedRegularity`
and the real-parameter comparison of `TwistedCharacter.StandardTraceFamily` to the
determinant-character operator.
