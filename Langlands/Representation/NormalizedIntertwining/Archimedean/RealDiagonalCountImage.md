# The diagonal image from two exterior count bounds

`realDiagonalCountImage` gives a sufficient condition for `RealExteriorDiagonalImage` when only the block at $p$ is translated. The blocks $p,q$ exhaust the Levi in either order. The block at $q$ stays unchanged and its center acts by the specified character. The translated block has a central projection onto the specified target. The shifted character supports must add to the target list as multisets. After padding, the real parts form two pairs of strings of positive lengths $d,r$, centers $c,c'$ and parameters $t,t'$ with $0\le t'\le t$ and $|c-c'|\le t-t'$.

The other hypotheses are the `RealDiagonalCountBound` conditions for the two blocks on the same exterior basis pieces. The first uses the raised parameter $t+m$ with no padding, the second uses $t'$ with the given padding. These conditions are inputs to the argument.

The proof combines `realDiagonalCountProjection` and `realDiagonalOneBlockImage`. For the latter, use the coefficient inclusion of `realDiagonalSupportedCoefficient` with degree zero on $q$. When $q$ comes first, precompose by tensor commutation. The compact actions commute with that exchange, and the two terms of the Lie action exchange order.

`realDiagonalCountPieces` gives a spanning family. If both counts at $q$ vanish, the basis vector is supported on $p$ and lifts through the coefficient inclusion. Tensor reassociation lifts the whole piece into the range of `realDiagonalAttach`. This range is stable under the diagonal Lie action by `realDiagonalAttach_action`, hence under the enveloping algebra by `lift_apply_mem`. The two count identities now give the local central operator required in `realDiagonalOneBlockImage`.
