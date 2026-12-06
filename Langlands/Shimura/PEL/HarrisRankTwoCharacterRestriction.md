# Pointwise character restriction for the single-place rank-two Harris group

`IsMultiplierOneRegularCharacter` describes a representative of a
multiplier-one operator trace. The representative is continuous on the
regular locus and gives the trace against restrictions of the supported
Harris tests, using the pullback of the supplied measure.

For an irreducible coefficient with the specified central character and
a rank-two packet representation with one real place, choose the
compact-finite summand from `harrisRankTwoTraceRestriction`. If \(\Psi\)
represents its multiplier-one trace, then the given full-group character
on the regular multiplier-one locus is \(\Psi+\Psi\circ c\), where \(c\)
is conjugation by the negative-multiplier swap.

The proof combines the two summand traces and uses the measure-preserving
swap to move the conjugation from the test to the second character.
This yields equality of the integrals against every Harris test supported
in multiplier one. If the pointwise difference is nonzero at a regular
point, a real linear functional makes it strictly positive there.
A nonnegative smooth bump supported in the corresponding open neighborhood
then gives a strictly positive integral. The bump is a Harris test by
extension along the positive split center.

If a summand fills the Hilbert space, the orthogonal complement is zero.
Its compressed trace vanishes, and the same localization identifies the
full character with the multiplier-one summand character.
