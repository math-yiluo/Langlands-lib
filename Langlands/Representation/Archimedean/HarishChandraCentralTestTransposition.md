# Haar transposition of central test operators

`HarishChandraCentralTestTranspositionStatement` fixes a smooth real Lie group
with finite-dimensional model and a right-invariant measure finite on compact
sets. Suppose the complex adjoint action comes from inner automorphisms in
the sense of `HasInnerComplexAdjoint`. For a central element \(z\) of the
complex enveloping algebra and compactly supported smooth tests \(f,h\), it
asserts

\[
  \int_G (R_z f)(g)h(g)\,d\mu(g)
    = \int_G f(g)(L_z h)(g)\,d\mu(g).
\]

Here \(R_z\) comes from positive differentiation along \(g y\), and \(L_z\)
comes from the left regular action, with differentiation along \(y^{-1}g\).
The pairing is complex bilinear.

`harishChandraCentralTestTransposition` derives the identity from invariant
integration by parts and the pointwise relation
\[
  (L_u h)(g) = (R_{\operatorname{tr}(\operatorname{Ad}(g^{-1})u)}h)(g).
\]
The generator case uses the derivative of inversion at the identity and
the conjugation rule for right translation. The two test actions commute
because the mixed invariant derivatives on the product group commute.
This extends the relation through products using the order reversal of
`tr`. The adjoint action fixes \(z\) by `adjointEnveloping_fixes_center`, giving
the measure-independent identity `leftEnveloping_eq_rightEnveloping_transpose_of_central`.
For the bilinear pairing, `integral_groupDirectionalValue_mul` gives
skew transposition on real generators. Complex linearity and
`bilin_envelopingAction` extend this to the enveloping algebra.
