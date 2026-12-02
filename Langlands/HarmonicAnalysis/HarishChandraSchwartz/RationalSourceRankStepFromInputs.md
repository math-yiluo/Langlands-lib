# The positive-rank projected-level step from the source wave-packet inputs

This module chooses all the data of the source normalization for one group
and applies the degree-zero operator construction to the four closed
wave-packet statements of `RationalSourceSynthesisInputsStatement`.

`pointProductEqualities_of_isIwasawaPair` turns an Iwasawa pair `G = PK`
into both product equalities `G = PK = KP`, by taking inverses.

`rationalSourceDegreeZeroOperator_of_inputs` takes split components `a p` of
the chosen Levi models, a special-vertex compact `K` with the Iwasawa
decomposition, a closed matrix height integral on `K`, and orbit finiteness
and source Fourier injectivity in strictly smaller relative rank. It
produces an operator with `IsRationalDegreeZeroOperator` for the Haar measure
giving `K` mass one. Its construction uses the following data.

- the quotient measures `sourceQuotientHaar (a p) K`, which are Haar,
  inversion invariant and give the image of `K ∩ M` mass one;
- the compact data `CompactData.atMinimalIwasawa`, all with compact `K`;
- the cocharacter presentations `CocharacterPresentation.ofCoverage`;
- the Weyl section comparison `WeylSectionComparisonData.atSourceCompact`;
- the density data `packetsAtCompact`, whose product hypothesis for the
  dynamic parabolic subgroups follows from the Iwasawa decomposition of the
  minimal parabolic by `isIwasawaPair_dynamicParabolic_of_minimal`.

The square integrability of `Ξ` against the height is
`rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound`, with the
Cartan data of `hasSpecialPacketCompact`. Temperedness of the induced
representations is `temperedInductionAt`. The finite-index condition on the
split components is `finiteIndex_splitValuationImage_of_isSplitComponent`.
The four wave-packet hypotheses come from `rationalSourceSynthesisHypotheses`,
the Schwartz membership from component continuity, the Fourier covariance
from `rationalSemistandardFourierFiberTransport`, and the induced character
symmetries from `semistandardInducedCharacterSymmetry`. The conclusion is
`rationalSourceDegreeZeroOperator_of_synthesis`.

`rationalSourceDegreeZeroOperator_of_synthesisInputs` chooses a split
component for each Levi model with
`exists_isSplitComponent`.

`rationalSourceProjectedLevelRankStep_of_synthesisInputs` proves
`RationalSourceSynthesisInputsStatement → RationalSourceProjectedLevelRankStepStatement`
by applying `rationalCuspidalProjectedLevelsFiniteAt_of_degreeZeroOperator` to
that operator.

[Waldspurger (2003), VIII.2 and VIII.4.1, printed pp. 321–322 and 327–328](https://doi.org/10.1017/S1474748003000082)
