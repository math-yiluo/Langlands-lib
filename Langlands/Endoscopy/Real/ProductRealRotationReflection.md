# Invariance of the elliptic character under the outer reflection

`Frame.PreservesMarking` asks that the image of each compact Cartan point is again on that Cartan, with coordinates obtained by a signed permutation preserving the signs of the real planes. The move may depend on the point. Its inversion parity is unrestricted. In particular the condition covers inversion of a single coordinate. It does not assert that such a move is realized by the special real normalizer.

## The parity calculation

Suppose a chamber weight at $i$ vanishes. `Chamber.markedAlternant_toggle` identifies the marked sums for opposite parities. Toggling the inversion at $i$ gives a bijection between the two indexing sets. It preserves the plane permutation and its sign. By `Chamber.exponent_toggle` and `Chamber.exponent_values` it also preserves the monomial, since the only affected exponent is zero.

`Chamber.markedQuotient_of_zero` proves covariance under any signed permutation, with the marking pulled back along the permutation. The even case is `markedQuotient_act`. In the odd case, substitution changes the parity class and supplies the sign of the permutation, which also occurs in the denominator since the orthogonal dimension is even. The toggle identity removes the change of parity. This calculation uses total division and holds at all coordinates.

## The individual characters

Assume discrete matching data, a stable orthogonal section, the connected real points and compact Cartan hypotheses, a connected Cartan subgroup, a positive system, independent frame forms, Haar measure, a rotation model and a complex chart. For a regular point and another Cartan point related by a move preserving the marking, `Frame.weightedCharacter_stable` proves equality of the two values for any complex coefficients on the oriented classes. The second point is regular by the transformation of the denominator. Stability supplies the unsigned ordered spectrum and the zero weight at the distinguished coordinate. The proof transports the coefficients by `spectralSigns` and uses `weightedCharacter_eq_markedAlternant` at both points. Since the marking is fixed, the covariance formula gives equality.

`Frame.classCharacter_stable` specializes to the indicator of one class. This establishes invariance on the regular compact Cartan. The passage to an intertwiner for a group automorphism requires transport of the discrete series and its regular character.
