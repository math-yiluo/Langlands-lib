# Central cutoffs for the two adelic tensor tests

`KPTraceCoverData.Cutoffs` requires a compactly supported continuous weight
on each centre whose translates by the corresponding rational central
subgroup sum to one.

`exists_cutoffs` assumes a nonzero, finite, right invariant measure on the
covering automorphic quotient and positive rank. The compact representatives
in `kpTrace_split_center_compact` yield the covering weight by
`exists_kpTraceRationalCutoff`. For the ordinary weight, take compact
representatives from `kpTrace_linear_center_reduction`. The projected
rational elements are rational in the norm one group by
`kpSplitCentreQuotientProjection_rational`, so the same cutoff lemma
applies there. Both choices are independent of the characters and tests.

`Cutoffs.compare` assumes compatible group Haar measures under projection,
continuous central characters trivial on the respective rational centres,
`MatchedCentralAverages`, and regular elliptic support of the two original
tests at one common finite place. Given operator traces for the compact
cutoff averages, it proves their equality. The proof uses
`kpTraceRationalCharacter.test` to construct the two central tests for
`kpTraceMatchedTests.operatorComparison_of_ellipticAt`. Their full averages
are exactly the functions in the matching hypothesis. Existence of the
operator traces is a separate hypothesis.
