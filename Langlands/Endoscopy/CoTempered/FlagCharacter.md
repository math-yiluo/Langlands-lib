# The selected member's split component character

This internal step for the selected standard module in AGIKMS, Theorem 6.5.1 (p. 114), determines the real part needed to separate opposite Jacquet exponents. The full inducing module may have more than one tempered constituent before twisting.

Let a smooth irreducible representation in subgroup coordinates embed into the pullback of a character twist of a normalized exponent-tempered representation of the rational Levi. `untwisted` returns the selected representation to the rational group and twists by the inverse character. `untwistedMap` uses the given embedding on vectors. The two character factors cancel in the equivariance equation.

Temperedness passes to this subrepresentation by injectivity, and irreducibility is unchanged by the group equivalence and scalar twist. Applying `normalizedTemperedTwistSplitCharacter` to this irreducible tempered representation and twisting back gives `selectedCharacter`. It acts by scalars on the specified member. Its normalized real part on the split component equals the restriction of the twisting parameter. This is a central character on the Levi, separate from the quotient of normalization factors in the diagram.
