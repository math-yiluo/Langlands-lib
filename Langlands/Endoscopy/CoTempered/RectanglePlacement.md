# Placing equal rows in the geometric lemma

Take a source with each block of size $dr$ and a target with $m$ blocks of
size $r$. Consider an intersection refinement of a minimal representative
for which each source piece has size divisible by $r$. The results in
`UniformRefinementCombinatorics` show that each source block has $d$ pieces.
`refinementBlockEquiv` identifies their disjoint union with the target
blocks.

The equivalence `placement` numbers source rows in reverse order, so a
sequence originally ordered by decreasing starts is indexed by increasing
starts. It sends a row and position to the target block of that refinement
piece. `placement_mono` is `refinementTargetIndex_strictMono` after changing
indices. The label of the target block recovers the original source row by
`refinementTargetIndex_label`. Since every target block occurs, equality of
two placements gives equality of the label functions. The result
`eq_of_targetBlockLabel_eq` for minimal representatives with whole target
blocks then identifies the two permutations.

Consequently, whenever $m$ is the number of rows times $d$ and the first
entry of each row $j$ is placed no earlier than $dj$, there is at most one
such minimal representative. Indeed `shuffle_forced` in `RectangleWords`
gives the same position $dj+i$ for every entry $(j,i)$ of both placements.
This is the internal combinatorial step for counting geometric pieces.
