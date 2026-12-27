# Smoothness of the normalized Levi constant term

The induction in Arthur, *A stable trace formula I*, §1, (1.7), and its
use in §2, pp. 30–34, require a restriction to the Levi at the original
places. `LeviConstantSmoothStatement` isolates the smoothness of the
normalized integral of `LeviParabolicFactors` on a specified source
component. Its input is `LeviConstantSupportStatement` for the same
universes. It applies to any test smooth on the ambient height domain
with compact support modulo the central torus, using the given radical
cells result for the parabolic decomposition.

`GeometricTests.SmoothAtPart` is the pointwise condition in
`GeometricTests.SmoothOnDomain`. It applies the predicate `ArchAverage.regular`
of `HeckeCompactSmooth` to the point and the component function.
Near each point the function must be
smooth in finitely many matrix entries at infinite places. The formula
therefore also gives local constancy in the finite directions.

Write $R(a)$ for the integral before multiplication by the square root
of the modulus, with the Levi element on the left of the radical element.
Write $L(a)$ for the same integral with their order reversed. The uniform
compact radical bound for $R$ gives local compact bounds for $L$ by
conjugation. Both integrals can thus be treated by compact averaging.
The identity $L(a)=\delta(a)R(a)$ for the positive action modulus gives
a local smooth formula for the modulus wherever $R$ is nonzero. Since
$\delta$ is a character, one such neighborhood suffices. If $R$ vanishes
everywhere, so does the normalized integral.

This is an internal analytic step. Finite compact type and agreement with
the specified constant term relation are separate issues.
