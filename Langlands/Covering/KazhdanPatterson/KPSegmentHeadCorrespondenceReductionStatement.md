# Reduction of the correspondence for segment heads

`KPSegmentHeadCorrespondenceReductionStatement` is a conditional form of Zou,
*Local metaplectic correspondence and applications*, Proposition 3.16, pp. 17–18.
Its conclusion is `KPSegmentHeadCorrespondenceStatement` in full, including the
cuspidality criterion, existence and lifting of the indicated heads for every
compatible genuine central character, and the description of all genuine
irreducible essentially square-integrable representations by such heads.

The five hypotheses separate the following ingredients of the argument.

* `KPMetaplecticCorrespondenceStatement` supplies the correspondence for fixed
  central characters. `KPLinearLiftUniquenessStatement` identifies linear lifts
  even before comparing their central characters.
* `KPHeadMaximalJacquetLiftStatement` detects proper cuts in the linear segment
  and identifies the linear segments attached to the two factors at a cut.
  This gives the cuspidality test and the induction step on the covering length.
* `KPCuspidalLiftExponentStatement` identifies the reducibility exponent and
  the lifts of real twists, permitting the terminal member to be treated as a
  twist of the initial cuspidal representation.
* `AllFieldBZ.SegmentHeadSquareIntegrableStatement` identifies the linear
  representations by their segments and controls their scalar characters on
  roots of unity. This explains the role of the order of the scalar character
  of the base in determining the two segment lengths.
