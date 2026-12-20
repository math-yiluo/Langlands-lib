# An isolated weight line on a split layer

`IsSplitPositiveLift` requires every positive root of the zero Levi to be
the Levi part of a transported positive ambient root with zero split
part. Here the two parts are taken in the Cartan splitting, using
`joinCartanWeight` from `ParabolicSplitCartan`.

`IsCartanLeviSplitting.isIsolatedBottomLine_splitWeightFactor` uses this
condition for a connected ambient group, an injective Cartan weight
transport and a matched `IsSplitCartanShift`. The target parameter is
imaginary and dominant. For a Hilbert bottom factor, the split layer
containing the transported bottom weight has `IsIsolatedBottomLine` at
its Levi weight with the specified starting Levi parameter.

The argument combines weight-space transport with the central character
calculation of `ParabolicSplitSpectrum`.

* The transported weight spaces span by the invertibility of the
  intertwining linear map on the finite module. Injectivity on weights
  and independence of distinct weight spaces imply that the transported
  bottom line remains the entire weight space of its weight. On a fixed
  split layer, the Levi weight equation and the split weight equation
  together give the joined weight equation by addition. This proves the
  multiplicity-one claim. Spanning follows from `iSup_splitWeightFactor`.
* A weight immediately below the line by a positive Levi root would lift
  to a weight below the ambient bottom weight by the corresponding
  positive ambient root. Adding it to the positive-root sum for this
  weight would give a nonempty positive-root sum equal to zero.
* A weight producing the desired shifted Levi character also produces the
  desired ambient character by `inducedBlockCharacter_eq`. The trace
  Casimir identity and dominance then force the positive-root sum to be
  empty. Uniqueness of the two parts of the joined weight identifies the
  Levi weight.
