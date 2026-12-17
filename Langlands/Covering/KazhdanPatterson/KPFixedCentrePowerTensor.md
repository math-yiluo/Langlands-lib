# Tensor tests with prescribed local traces

`KPTraceCoverData.RealizesPowerTraces` relates two factors in the adelic coordinates at one finite place to a Schwartz–Bruhat test $t$ in the local twisted extension. The factors are an ordinary test $l$ and a covered test $y$ transported from twisted coordinates. For every genuine admissible representation the trace of $y$ is $b$ times its trace on $t$. For an admissible pair satisfying the character lift identity, the ordinary trace of $l$ is $a$ times the covered trace on $t$.

`HasOutsideUnits.exists_powerTensorOfKind` assumes the following data in rank at least two.

* The compatible characters satisfy the positive real condition on the ordinary side. Fix Borel Haar measures on the centres, a local splitting datum at each finite place, and the two families of finite-place group Haar measures.
* The averages of the tail units give `HasOutsideUnits` outside a finite set $Y$. Spherical orbital transfer holds.

The theorem gives two families of nonzero trace multipliers, one pair per finite place. Now supply compact tests at infinity satisfying `LocalTest` there and `MatchesAtInfinity` after central averaging. At the places of $Y$ supply tests on the local twisted extensions supported over regular powers, with at least one supported over elliptic powers. Then a `HasMatchingTensor` exists with `RealizesPowerTraces` at every place of $Y$. The compact factors equal the given tests at infinity and the prescribed tail units at the remaining finite places.

The final argument of `HasMatchingTensor` records the choice between pointwise and orbital matching. `HasOutsideUnits.exists_powerTensor` specializes to the default pointwise case.

## Construction

Choose the multipliers simultaneously using `exists_powerTraceFactors` with the central measures in finite-place coordinates. Choose the pairs $l,y$ at the places of $Y$ and use the twisted equivalence to write the second factor in the local coordinates of the adelic cover. Define both families by cases on the place. The hypotheses of `HasOutsideUnits.matchingTensorOfKind` at the selected places follow from the local construction. The equality at infinity leaves the sign choices in `MatchesAtInfinity` unchanged. The two local trace identities then give `RealizesPowerTraces` with the original choices of $l,y$.
