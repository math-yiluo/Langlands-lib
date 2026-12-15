# Comparison of centralizers on rational and adelic points

`similitudeFibreCentralizerComparison` first takes the centralizer field from
`similitudeRegularCentralizerFieldsExistence`. After any extension of the
coefficient algebra, `exists_gramCentralizerMap_of_commute` writes each
centralizing unit as the image of a unit in a commutative tensor algebra.
This gives the commutativity needed by `similitudeGramCentralizerTransport`.

The proof uses an equivalence from scheme points to algebraic similitudes
intertwining the two twists. It transports the ordered norm through this
equivalence and pulls the twisted centralizer back to the original group.
For the ordinary fibre the equivalence is `affinePointsEquiv`, with identity
twist and length one. For the norm fibre it is `upperGramPoints`. The Weil
unit is injective by closed immersion. Galois descent identifies its image
with the points fixed by the generator, since the generator's powers exhaust
the Galois group. Iteration of the Galois action gives the period condition.

After a coefficient map, the algebra conjugator still gives the prescribed
unit coordinate. Every point conjugator of the same norm has the same action
on centralizing units by `conj_eq_on_commutativeCentralizer`. Multipliers
are unchanged, so the two point images agree.

The ordinary adelic conjugator comes from
`exists_adelicGramConjugator_of_stableClass`. For an ordinary principal point,
stable conjugacy at the cutoff place gives a ground field conjugator whose
equation extends to the tensor model. The two twisted cases use the norm and
multiplier equations in `exists_adelicTwistedGram` and
`exists_rationalTwistedGram` respectively.
