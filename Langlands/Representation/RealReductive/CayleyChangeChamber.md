# Chamber independence of finite Hilbert sums

For a parabolic pair $P$, a vector in its split part is an
`IsRegularDirection` when every Lie algebra element commuting with the
vector commutes with the entire split part. `withRegular` uses such a
vector as the defining regular element, keeping the split part and the
Levi data. `exists_orderedRegular` gives a direction realizing any finite
sequence of priorities. For every root positive at the resulting direction,
the first nonzero evaluation in the sequence is positive, if there is one.
Induct on the length, using `exists_lexRegular` from `VoganFlagChamber` to
place the head before the direction obtained for the tail. For an empty
sequence use the original regular element.

The chamber comparison follows from the induced character formula. In
`inducedCharacter_withRegular` the two class functions agree by definition.
The choice of Levi class representatives, the discriminants, the Levi
coordinates and the coefficient character all use the unchanged split
part. On full real points and for basic data `character_withRegular`
therefore gives equality of ordinary characters for the product Haar
measure. Indeed `character_eq_inducedCharacter_integral` integrates the
same density against the same split average because the central exponent
has not changed.

Now assume the exponent is imaginary. `isOrthogonalSumOf_of_withRegular`
transfers a finite orthogonal sum of irreducibles from the new chamber to
$P$. Here the summands are in the Hilbert universe of the induction.
Both inductions are unitary. Take a finite irreducible decomposition of
the original induction by `exists_isOrthogonalSumOf_normalizedInduction`.
Each summand of either decomposition has a global character. Trace
additivity for the given sum and the chamber comparison identify its
character sum with the trace of the original induction.
`IsOrthogonalSumOf.of_hasGlobalCharacterSum` recovers the Hilbert sum
with the prescribed summands. This immediately transports
`HasFineInductionSum` with its original number of terms.
