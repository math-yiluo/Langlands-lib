# Absolute tori for the two exceptional reflection tests

The two opposite-sign cases of `RowReflectionTest` need logarithmic pairing identities for adjacent pairs. This construction is an intermediate step in studying the normalization comparison of Mœglin–Waldspurger I.6.3 (13), p. 164. The reduction to the absolute tori is derived here.

`Direction.PairTori` uses the original root datum on the geometric side and the flipped datum on the logarithmic and complex dual sides. It fixes the three covers, scalar map and evaluations of the cup on absolute periods. Both constructions take a direction, an adjacent chamber with its signs, a system of pairs on the wall, the logarithmic reflection action with trivial scalar action at the reflection, and the two indicated matrix blocks.

* `period` handles a positive geometric block and a negative dual block. The geometric coroot is assumed to have the row exponent on the coroot norm. The logarithmic coroot has an integral exponent on the root norm, also used for the diagonal of the negative block. The chamber leaves this index unchanged. The two highest-root sum identities therefore give the geometric coroot formula and the diagonal needed for `corner`. The scalar map commutes with integral powers. `Periods.corner` evaluates the right pairing on the lifted tuple.
* `cube` handles a negative geometric block and a positive dual block with a chosen square root of two. It assumes the logarithmic twist or its inverse, pullback of absolute characters and factorization of the logarithmic root through the coroot norm. The absolute wall actions then give the slice conditions by `slice_of_norm`. Both degrees of the scalar map preserve the adjacent coordinates. `Periods.first` and `Periods.second` give the left pairing with a single tuple character, trivial at the identity tuple.

These constructions supply `PeriodData` and `CubeData`. The absolute period evaluation and the matrix blocks are still inputs.
