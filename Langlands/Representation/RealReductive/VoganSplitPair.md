# A minimal parabolic in the theta-stable Levi

For Vogan character data let $L$ be the real Levi of the theta-stable parabolic
constructed from the compact weight and $\mathfrak a$ the split part of the given
Cartan. This module establishes the group and minimality conditions used in
`VoganCharacterData.HasThetaStableData`.

* `exists_splitPair` chooses a regular element of $\mathfrak a$ by the joint
  eigenspace argument of `MinimalParabolicPairExistence`. Split maximality from
  `VoganSplitCentralizer` implies the centrality condition on a parabolic pair.
  In fact `splitPair_minimal` gives minimality for every pair in $L$ with that
  split part. `initialPair` chooses one such pair. Its chamber is arbitrary.
* `splitPair_centralizer` identifies the Lie algebra of the centralizer of
  $\mathfrak a$ in $L$ with the original real Cartan. One direction uses the
  regular translate argument in `VoganSplitCentralizer`, the other uses
  commutativity of the Cartan and its inclusion in the Levi.
* For `splitPair_fixes_cartan`, inner type passes from the connected real points
  to $L$ and then to the Levi group of the minimal pair. This group fixes its
  Lie algebra center pointwise, hence fixes the entire Cartan.
* `splitPair_zeroLevi` proves that the zero Levi maps onto the compact Cartan
  factor. Minimality identifies it with the compact part of the split
  centralizer, giving one inclusion by the preceding result. Conversely any
  element of the compact Cartan factor centralizes the grading generator, so
  belongs to $L$ by `compactGrading_normalizer_eq`. It also centralizes the split
  part and belongs to the maximal compact subgroup of $L$.
