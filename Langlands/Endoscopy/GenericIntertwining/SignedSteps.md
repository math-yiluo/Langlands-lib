# Signed inversion order by adjacent exchanges and last-block reflections

The reduction of AGIKMS v3, §2.3, pp. 41–42, factors an intertwiner into maximal steps. This finite calculation orders the classical block labels of `ClassicalTable.inversions` for that reduction. It works with the full signed permutation set. Realizing a step in a given group, including its choice of component, is a separate question.

A signed permutation $w$ records the position and the sign of each original block. `initial` gives the original order with positive signs. `exchangeAt` exchanges two positions, and `reflectAt` changes one sign. A `MaximalMove` from $v$ to $w$ is one of two moves, specified using its endpoint $w$.

* For original indices $i<j$, the positions must be adjacent. If $i$ now occurs first its sign must be negative. If $j$ now occurs first the sign of $i$ must be positive. The label is the pair with Boolean equal to the exclusive or of the two signs. Thus it is the sum root for unlike signs and the difference root for like signs.
* A reflection sends the last block from positive to negative. Its label is the original index of that block, representing a whole maximal classical step.

`MaximalMove.inversions_eq` proves that the label is new and is the only change to the inversion set. An adjacent exchange preserves the relative order of all other pairs. On the exchanged pair one checks the two Boolean labels using `SignedPermutation.inverted`. The last sign occurs in no pair inversion test because the earlier position decides that test.

For `exists_maximalMove`, take the rightmost block of negative sign. If it is last, undo its reflection. Otherwise its right neighbor is positive and the two positions admit an exchange in the reverse direction of the construction. If all signs are positive, an adjacent descent of the inverse permutation supplies the final exchange unless the order is initial.

A `ReducedPath w l` starts at `initial` and appends one label for each move up to $w$. Induction on inversion cardinality gives `exists_reducedPath`, including the empty path. Conversely `ReducedPath.enumerates` shows that every such list has no repetitions and its finite set is exactly `ClassicalTable.inversions w`.
