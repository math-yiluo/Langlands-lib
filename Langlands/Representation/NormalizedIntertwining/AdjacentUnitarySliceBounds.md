# Bounds for the numerator on the regular unitary slice

`maximalCompactHaar` supplies a Haar measure on the maximal compact
subgroup \(K\) with its Borel structure. The compactness of \(K\)
makes the measure finite, and the Haar property gives positive
measure to nonempty open subsets. These are the measure hypotheses
for the compact inner product on induced sections.

`adjacentSliceRestriction_hasBoundedSliceTestsOn` assumes the normalized
adjoint relation, the adjacent inverse relation, and existence of
unnormalized presentations. For irreducible admissible blocks with
invariant positive forms, the proof takes the product core on the
permuted block tensor and pulls it back to the source tensor. It uses
the same Haar measure to integrate the two pairings over \(K\).

A point of the unit circle is realized by a purely imaginary parameter
on the active slice. On the common regular locus the adjoint and inverse
identities give equality of the compact self-pairings. Transport from
parameter zero preserves the source pairing, and transport back to
zero preserves the target pairing. Thus the transported regular value
has norm equal to the fixed norm of the source section. Multiplication
by the denominator gives the corresponding bound for the transported
numerator. The restricted denominator evaluates to the full
denominator on the slice.

For each fixed source section the numerator is a polynomial vector
family in the induced space at parameter zero. Its value span is
finite dimensional, so a scalar algebraic linear test is bounded
there by a constant times the norm. This gives
`RationalFamily.HasBoundedSliceTestsOn` on precisely the common
regular locus used in the compact pairing argument.
