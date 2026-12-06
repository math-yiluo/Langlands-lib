# Wigner's lemma for the Harris relative cohomology

The theorem `harrisCohomologyInfinitesimalCharacter` proves
`HarrisCohomologyInfinitesimalCharacterStatement`. In each degree with
nonzero relative cohomology, every element of the centre of the complex
enveloping algebra acts by the same scalar on the finite part and the
contragredient of the algebraic coefficients.

The character comparison is Wigner's lemma as in Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, second edition (2000), I.5.3(ii), p. 17. The proof
works on the relative cochains of the Harris pair. The complex Lie chart
identifies real adjoint actions with matrix conjugation, which fixes the
enveloping centre pointwise. It also gives finite dimensionality of the
complex Lie algebra. Schur's lemma for the complex coefficient action
supplies the scalar of the transposed central element, and the dual
pairing identifies it with the scalar of the original element on the
contragredient.

The infinitesimal character hypothesis gives the scalar on the finite
part. Both actual actions have the covariance required by the
central-element insertion homotopy. If the two scalars differed, the
homotopy would make the relative cohomology a subsingleton, contrary to
the hypothesis. This argument applies to each central element. The
proof uses the infinitesimal character and the nonzero cohomology
directly, so the real central character hypotheses of the statement
are unused.
