# Pointwise character restriction for the single-place rank-two Harris group

`IsMultiplierOneRegularCharacter` describes a representative of a
multiplier-one operator trace. The representative is continuous on the
regular locus. It gives the trace, for the pullback of the supplied
measure, against the restriction to the multiplier-one subgroup of every
Harris test whose restriction to the norm-one section vanishes at all
points of multiplier different from one. A Harris test is a function on
the full real group, covariant under the positive split center, so the
support condition concerns only its restriction to the norm-one section:
multiplying by a positive central scalar \(t \neq 1\) changes the
multiplier to \(t^2\) and the test value by a unit, so a test vanishing
on the whole full group outside multiplier one would be zero.

For a Haar measure on the norm-one group, an irreducible coefficient with the specified
central character and
a rank-two packet representation with one real place, choose the
compact-finite summand from `harrisRankTwoTraceRestriction`. If \(\Psi\)
represents its multiplier-one trace, then the given full-group character
on the regular multiplier-one locus is \(\Psi+\Psi\circ c\), where \(c\)
is conjugation by the negative-multiplier swap.

The proof combines the two summand traces and uses the measure-preserving
swap to move the conjugation from the test to the second character.
This yields equality of the integrals against every Harris test whose
restriction to the norm-one section is supported in multiplier one.
If the pointwise difference is nonzero at a regular
point, a real linear functional makes it strictly positive there.
A nonnegative smooth bump on the norm-one section, supported in the
corresponding open neighborhood inside multiplier one, then gives a
strictly positive integral. Extension along the positive split center
makes the bump a Harris test, whose restriction to the norm-one section
is the bump.

If a summand fills the Hilbert space, the orthogonal complement is zero.
Its compressed trace vanishes, and the same localization identifies the
full character with the multiplier-one summand character.
