# Orbital comparison of averaged tensors and extraction at a finite place

`KPSectionTensorPair` requires continuous compactly supported adelic tensors, local cover factors transforming by the inverse character and normalized on the lifted levels almost everywhere, and the standard unit formulas on both sides away from finitely many places. For a rational $x$ with regular elliptic $n$th power, `KPSectionTensorRelation` compares the two split averages on the orbits of $x$ and its lifted power. It uses the scalar `kpSectionSplitScale` and requires the relation in every common geometric normalization.

## From local to adelic

Choose a restricted family $z$ representing the rational lift of $x^n$. Assume that the local orbital integrals for $x$ and $z$ match at every place for every translated slice. Then `kpSectionTensorRelation_of_match` proves the averaged relation. The split change of variables gives an equality to check between two iterated integrals. Take a common finite set large enough for the unit formulas and `exists_kpSectionSliceFactors`. In each inner integral the selected factors agree by local matching and the complementary scalar is common, giving equality at each outer parameter.

## Extracting a local identity

At a finite place $v$, `KPSectionCalibration` asks for a replacement of the linear factor at $v$ such that the integrated linear orbital integral `kpSectionLinearPeriod` is nonzero for a given geometric measure system. Suppose the averaged relation holds and all translated local tests match away from $v$. Under this calibration hypothesis `kpSectionTensorRelation_extract` gives the local Weyl-normalized equality at $v$ for a nonzero regular right-invariant measure on the root centralizer quotient.

Indeed include $v$ in the selected set. In each of the linear, cover and replacement products the factor there is independent of the split parameter, since finite components of the split scalar are trivial. Pull these factors outside the integral. All remaining factors give a common integral, nonzero because multiplication by the replacement factor gives the nonzero calibration. Cancelling it proves the local identity even if the original linear or cover factor vanishes. The argument provides the quotient measure from the simultaneous factorization.
