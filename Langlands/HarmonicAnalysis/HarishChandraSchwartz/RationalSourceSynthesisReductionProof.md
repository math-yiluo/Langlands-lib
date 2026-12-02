# Proof of the reduction to the source wave-packet inputs

`rationalSourceSynthesisReduction` proves
`RationalSourceSynthesisReductionStatement` from the four wave-packet
inputs bundled in `RationalSourceSynthesisInputsStatement`.

`rationalSourceRank_of_synthesisInputs` applies `rationalSourceRankInduction`
to `rationalSourceProjectedLevelRankStep_of_synthesisInputs`. The induction
uses the rank-zero base and the finiteness of projected cuspidal levels at
positive rank. It gives orbit finiteness and source-normalized Fourier
injectivity for groups of relative semisimple rank less than `n`, for every
bound `n`.

`rationalSourceDegreeZeroOperator_of_synthesisInputs_allRanks` applies
`rationalSourceDegreeZeroOperator_of_synthesisInputs` with those two
induction hypotheses at the bound `relativeRootRank i`. It gives an
operator satisfying the six laws in `IsRationalDegreeZeroOperator` for
each supplied special-vertex compact `K` and closed matrix height integral
on `K`, with the Haar measure giving `K` mass one.

The reduction follows Waldspurger's induction on semisimple rank and his
use of the degree-zero operator to obtain finite projected cuspidal levels.
[Waldspurger (2003), VIII.1, VIII.2, VIII.4.1 and VIII.5, printed pp. 320–322, 327–328 and 331–332](https://doi.org/10.1017/S1474748003000082)
