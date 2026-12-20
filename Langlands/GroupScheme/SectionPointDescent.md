# Representing a comparison from its values

`SectionPoint.Formula` describes an operation taking an element fixing
$\epsilon(\chi(x))$ to an element fixing $x$, naturally on all test
schemes and preserving multiplication. It is an internal form of the
Yoneda argument for the morphism from the pullback of the section group
to the stabilizer.

Evaluate on the identity of the source scheme and use `stabLift` to get
an arrow over the action space. Naturality computes the arrow on every
point by restricting this universal input. After applying the stabilizer
inclusion, preservation of products follows from multiplicativity of
the formula and of `SectionPoint.input`. Injectivity of the inclusion
and `Semidirect.isMonHom_of_mul_comp` give a group homomorphism.
`Formula.sectionAt_hom` recovers the original operation using the
surjectivity of the input description.
