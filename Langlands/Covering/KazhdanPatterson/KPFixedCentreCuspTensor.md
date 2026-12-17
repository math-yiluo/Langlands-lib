# Matching tensors with two supercusp factors

Let $Y$ be a finite set of finite places and fix the splitting data at each finite place. `KPTraceCoverData.IsCuspPowerTuple` imposes four conditions on a family of covered Schwartz–Bruhat functions indexed by $Y$.

* Every function is supported over regular powers.
* Some function is supported over elliptic powers.
* Some function has ordinary star pullback with vanishing two-sided constant terms.
* Some function is a covered supercusp form.

The last three places need not be distinct. These conditions collect the support hypothesis for `HasMatchingTensor` and the finite vanishing hypotheses for the two operator constructions.

`HasOutsideUnits.exists_cuspPowerTensor` assumes the spherical orbital transfer statement, rank at least two, compatible central characters with the ordinary character trivial on positive real ideles, and the outside unit identities for the central averages. Given the covered group Haar measures, it fixes ordinary group Haar measures and nonzero trace multipliers on both sides at every finite place. For any infinite local tests satisfying orbital matching after central averaging and any `IsCuspPowerTuple`, it gives a matching tensor pair. This pair has the prescribed infinite factors, the standard tails outside $Y$ at finite places, a supercusp factor on each side and the two identities of `RealizesPowerTraces` at every place in $Y$.

## Proof

Choose the measures and multipliers simultaneously by `exists_cuspPowerFactors`. For each member of $Y$ choose the ordinary and covered factors for the prescribed test. Extend by the given infinite factors and the unit tails. `HasOutsideUnits.matchingTensorOfKind` assembles the orbital matching, using the elliptic witness to get both elliptic support conditions. The other two witnesses give `kpTraceLinearAt` and `HasCoverCuspFactor` separately by the local vanishing implications. The same local choices supply the trace identities.
