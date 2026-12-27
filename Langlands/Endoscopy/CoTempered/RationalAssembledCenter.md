# The common center correction for assembled comparisons

Let \(H\) be the identity component of index two, with chosen nonidentity
component representative \(\epsilon\). For split center ranks \(Z\) with
total dimension \(z\) and fixed dimension \(z^+\), write \(\chi_Z\) for
the quotient sign character raised to \(z-z^+\). This is the correction
used in the character comparison for the extension in AGIKMS §§B.4–B.5.
The constructions below use the same character at every support rank of
a finite-length coefficient.

* If \(M\le H\), `OppositeChart.assembledInsideTwist` follows the comparison
  from standard to opposite induction by the equivalence `Support.twistBy`
  on the two supports of the target. In the nontrivial character case the
  equivalence has opposite signs on the two supports. This permits either
  quotient character, in particular \(\chi_Z\) in `assembledCenterInside`.
* If \(\epsilon\in M\), `OppositeChart.assembledCenterMate` starts with a
  matching rational action on the faces and the Levi, and an identification
  of the assembled Levi dual with the prescribed model up to the Levi center
  correction. The comparison from opposite to standard induction has
  character equal to the exterior sign times that lifted correction. The
  equivariance of the face embedding makes its complementary root set
  invariant. Thus `CenterRanks.comparisonCharacter_eq` identifies the product
  with \(\chi_Z\), including for a nontrivial orbit in the complement.
  `AssembledComparison.atCenter_apply` shows that expressing the character
  this way leaves the vector map unchanged.

In both cases the resulting `AssembledComparison` has the character used
by the center-corrected summand maps in `RationalAssembledLabels`.
