# Functional equation for prescribed completed Hecke L-functions

`HeckeCharacter.HasCompletedFunctionalEquation` asserts the existence of an
entire nowhere vanishing function \(E\) with
\(\Lambda(s)=E(s)\Lambda^\vee(1-s)\) off a discrete set.
`HeckeCharacter.IsCompletedLFunction.exists_functionalEquation` proves this
property for a completed L-function \(\Lambda\) of \(\chi\) and a completed
L-function \(\Lambda^\vee\) of \(\chi^{-1}\).

The proof applies Tate's functional equation (Tate 1979, Theorem 3.5.3) to the
standard adelic additive character and the real and complex presentations from
the two given completions. For each completion, the Euler products agree on a
common right half-plane after multiplication by the same reciprocal
archimedean factors. The meromorphic identity theorem gives equality of the
products on punctured neighborhoods. The reciprocal archimedean product has
a nonzero meromorphic germ at every point, so one can cancel it. The finite
product of the remaining local epsilon factors is entire and nowhere
vanishing.
