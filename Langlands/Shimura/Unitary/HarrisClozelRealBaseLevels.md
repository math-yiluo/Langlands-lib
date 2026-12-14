# Product levels over the totally real subfield

Given open subgroups $U_w$ at the finite places of the CM field $F$, `divisionRealBaseLevel U v` is the pullback of $\prod_{w\mid v} U_w$ along `divisionRealBaseFactors` at a finite place $v$ of $E$. It is open and it is compact when all the $U_w$ are compact. For every CM adelic point $x$, `atPlace_mem_divisionRealBaseLevel` tests membership of the regrouped component at $v$ by testing membership of each $x_w$ in $U_w$.

The family inherits uniform integrality (`isUniformlyIntegral_divisionRealBaseLevel`). If each CM adelic point belongs to the CM levels almost everywhere, the corresponding property holds over $E$ (`eventually_mem_divisionRealBaseLevel`). Under these two hypotheses, `eventually_divisionRealBaseLocalTwist_mem_iff` proves that outside one finite set the local twist preserves membership in the product level for every local point.

## Origin and proof

The construction uses `divisionRealBaseFactors_atPlace` and `IsUniformlyIntegral.compactProductLift`. For the uniformity arguments, if a property holds almost everywhere for every selection of points in a family, it holds for all points outside one finite set. Otherwise select a counterexample at each place where the property fails.

* `uniformlyIntegral_of_level_selections` applies this observation to integrality of each regular function when every selection is realized by an adelic point. For the product levels, unpack a selection into its CM components, lift by uniform integrality over $F$, and regroup.
* Eventual membership follows because the finite set of exceptional CM places has finite image in the places of $E$.
* `eventually_mem_iff_of_level_automorphism` applies the same selection argument to the images of a lifted adele under an automorphism and its inverse. If projection intertwines the automorphism and the local automorphisms, eventual membership of both images gives the two inclusions for the local subgroups. Apply this with `atPlace_divisionRealBaseTwist`.
