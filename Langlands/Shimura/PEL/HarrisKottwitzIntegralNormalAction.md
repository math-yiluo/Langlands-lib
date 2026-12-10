# The free deck action for integral Harris levels

For a normal inclusion \(U \subseteq W\) of compact open tame levels, the
quotient \(W/U\) is finite. Right translation on away frames preserves the
coarse class. For fixed Harris datum and the inputs of
`integralLevelFunctor`, consider a connected locally Noetherian test scheme
over the prime-local base. Two fine classes with the same coarse image
differ by a translation. A prime-to-\(p\) isomorphism identifying their
coarse images transports the fine orbits to a common tuple. Comparison at
one geometric point determines the translated orbits everywhere by finite
étale paths.

A translation fixing a fine class gives a coarse self-isomorphism.
Sufficient smallness makes its action on the away Tate module trivial.
Freeness of right translation on a compatible frame then forces the
translation to belong to the fine level.

Given a fine-level `IntegralRepresentation`, Yoneda transports these maps
to the representing scheme over the prime-local base.
`normalDeckMap g` uses the transporter with element \(g^{-1}\).
`residualDeckAction` sends the class of \(g\) to `normalDeckMap (g⁻¹)`, so
that `act g ≫ act k = act (g * k)`. The hypothesis
`TameLevelSufficientlySmall D p W` makes this action free.

Kottwitz, *Points on some Shimura varieties over finite fields* (1992),
§5, pp. 390–391 gives the prime-to-\(p\) isogeny classes and invariant
frame orbits. The opening paragraph of §6, p. 392 describes the normal
refinement covering and the right-translation isomorphisms.
