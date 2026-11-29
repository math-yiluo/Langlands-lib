# Finite square-integrable span of normalized convolutions on the imaginary axis

`Langlands.Global.normalizedConvolutionImaginarySpan` proves
`NormalizedConvolutionImaginarySpanStatement` for number fields in universe
zero. For an inducing form in \(A^2_P\) and a left-finite test function, it
gives a finite family in the same \(A^2_P\) whose complex span contains
the actual normalized convolution at every imaginary parameter. The
statement retains the presented parabolic, its geometric unipotent
radical and Levi retraction, the supplied maximal compact with its
parabolic Iwasawa factorization, and the compatible Haar measure.

## Proof

1. Apply `parabolicLeviCenterRestriction` at universe zero to obtain
   finite restriction of the ambient enveloping center to Levi centers.
   At the identity translate, `infiniteLeviRestriction` evaluates along
   the Levi inclusion by \(g \cdot 1 = g\). The center intertwining
   identity for left radical-invariant slices and
   `adelicEnvelopingCenterConjugation` give the inputs to
   `inducedConvolutionUniformCenterReduction`. This gives one ideal of
   finite codimension annihilating the smooth infinite slices of every
   normalized convolution in the parameter family.
2. Apply `arithmeticHarishChandraFiniteness_of_leviCenterRestriction` to
   the same Levi-center theorem. The resulting arithmetic finiteness
   theorem and finite Levi-center restriction give parabolic
   Harish-Chandra finiteness by
   `parabolicHarishChandraFiniteness_of_arithmetic_and_center`.
3. `normalizedConvolutionImaginarySpanReduction` applies parabolic
   finiteness with the common center ideal, open finite level and
   archimedean compact profile space. The convolution values satisfy
   the square-integrable inducing form condition. The reduction selects
   a finite subfamily of those values whose span contains all the
   imaginary-parameter values.

This is the composition of the center and finite-span reductions in
`AdelicInducedConvolutionCenter` and
`AdelicNormalizedConvolutionImaginarySpanReduction`. It implements the
finite Levi-center restriction and fixed-data finiteness argument from
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*
(1995), I.2.17, printed pp. 37–38 (PDF pp. 20–21), with the
unnormalized Levi restriction at the actual archimedean points.
The chapter PDF is registered as
`moeglin-waldspurger-1995-growth-and-constant-terms` with SHA-256
`296dcb3e7170bb0c2689cf0c79136a43cd86976df2b4c51f027cf9365f7fe988`.
