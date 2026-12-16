# The direct inducing coefficient for a real parabolic in a theta-stable Levi

Let `P` be a real parabolic of the Levi of `Q`. Given a module of the real
parabolic pair, `mixedInput` inflates it along the projection of the inverse
image and twists it by the determinant of the full nilradical of `Q`.

For an admissible inducing Hilbert representation `σ` of the zero Levi of
`P` in `max u v w` and exponent `ν`, `standard_normalized_iff` characterizes
standard induction of the Harish-Chandra module of the normalized induction
of `σ`. It is the derived right adjoint along `Q.mixedMap P` in degree
`Q.degree` evaluated on `mixedInput` of the normalized real parabolic
coefficient of the Harish-Chandra module of `σ`. The output universe is
arbitrary.

The proof first inflates a real parabolic adjunction to the inverse image.
Restriction along the sections recovers the original actions since the
projections split. The nilradical acts trivially on both inflated modules,
so the counit intertwines its action and `mixedAdjoint_of_real` applies.
Twisting the output by the nilradical determinant and the coefficient by
its restriction preserves the counit by `IsRightAdjointValue.detTwist`.
The resulting `mixedInput_adjoint` applies to the real parabolic adjunction
for normalized induction. The characterization follows by derived induction
in stages through the inverse image. This comparison uses the pair-module
constructions of the two inductions.
