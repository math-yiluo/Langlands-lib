# Finite factors for the joint adelic test

Let the complement of a finite set of finite places be tame. At the selected places take ordinary tests and anti-genuine covering tests in twisted coordinates, with orbital matching at each matrix whose power is regular semisimple. The ordinary family `kpJointFiniteLinear` uses the integral subgroup indicator elsewhere. The covering family `kpJointFiniteCover` transports each selected test by `kpTraceTwistedEquiv` and uses `kpTraceTailUnit` elsewhere.

The theorem `kpJointFiniteData_of_selected` proves that these rank-two families satisfy `kpJointFiniteData` under the unit comparison `KPTraceCoverData.kpTraceTameUnitTransfer`. This construction is internal to the adelic matching argument. The selected tests are arbitrary functions subject to covariance and orbital matching, so the set can also include finitely many tame places with nonunit tests.

## Proof

`kpJointCompactUnit_eq` identifies the covering tail unit in twisted coordinates. Outside the inverse image of the integral subgroup both functions vanish. Over an integral matrix the local section belongs to the lifted level. The coordinate equivalence carries this level to the image of the tame splitting, and projection determines the split element uniquely. Removing that element leaves exactly the image of the original coefficient. Its local character equals the global coefficient character on the original coefficient. This proves equality on every lift.

On the ordinary group the integral rings agree, so the indicator becomes `kpIntegralUnitFunction`. `kpJointCompactUnit_match` applies `kpCompactUnitTransfer` with the normalized tame splitting and the diagonal law for the finite-place cocycle. At a selected place, composing with the inverse coordinate equivalence recovers the given match, and the formula for embedded coefficients transports anti-genuineness. At all other places use the unit match and covariance of `kpTraceTailUnit`. Since the selected set is finite, the two eventual unit conditions follow directly.
