# The comparison on the regular open of a twist

`TwistedRegularComparisonStatement` expresses the regular-locus assertion
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, Lemma 2.1.1,
pp. 29–30, in terms of the comparison defined in étale coordinates.

Take toral and pinned group twists over a scheme over a field satisfying
`GoodCharacteristic`, equipped with a `ToralTwist.KostantPair`. On the
regular open of the twisted Lie scheme, the universal stabilizer is smooth
and commutative. Let a split comparison be canonical on the split regular
locus. Any group homomorphism from the pullback of the twisted section group
to the twisted universal stabilizer agreeing with that comparison in every
frame restricts to the canonical transport on the twisted regular open. In
particular the restriction is an isomorphism of group schemes.

Existence of the homomorphism specified by these frames is the separate
assertion `TwistedCentralizerComparisonStatement`.
