# Component action on the induced terminal quotient

Fix a `FaceAction` for a comparison \(E\) from the inner family \(C\) to
the ambient family \(D\). Assume the parabolic quotients of both families
are compact, the ambient group is Hausdorff and the coarse parabolic is
closed. This internal calculation compares the extension in AGIKMS
Appendix B, §§B.4–B.5, with the signed face map of `General.FaceTerminal`.

Write \(P_X\) for `Comparison.terminalMap` on \(X\) in degree \(k\).
Its target degree is \(k\) plus the number of exterior roots. Let \(T\)
intertwine the smooth coefficients \(X,Y\) over the ambient automorphism,
and let \(T_D\) denote its signed transport on the ambient terminal
quotient. `FaceAction.induced` defines \(T_C\) by normalized restriction,
signed terminal transport on the Levi, and normalized induction.
If \(b\) acts on the ambient roots and \(U\) is the complement of
the embedded Levi roots, `terminalMap_hom` and `terminalMap_apply` give
\[
 T_D P_X = o_b(U)\, P_Y T_C .
\]
Here \(o_b(U)\) is the orientation sign on \(U\). The morphism version
uses pullback by the ambient automorphism on the target. The formula
holds for every degree without a concentration or finite length assumption.

`generator` induces the inclusion of a Levi term followed by the quotient
projection. For `generator_ext` we first cancel the induced quotient
projection, which is surjective by exactness of normalized induction.
The identity on the degree is a sum of projections followed by inclusions.
Applying the additive functor to this sum proves joint epimorphy.

On these generators `terminalMap_generator` computes the signed face
coefficient. `induced_generator` computes the signed permutation by
evaluating sections and using `Transport.onTerminal_into`. The unsigned
term maps agree by `FaceAction.component`. The resulting scalar equality
is `orientationSign_face`, so the two maps agree up to the stated sign
on generators and hence on the whole quotient.
