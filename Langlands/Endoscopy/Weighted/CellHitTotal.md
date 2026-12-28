# The total over all hits

`ChamberCells.AllHits` consists of triples $(i,j,\gamma)$ of a class, a chamber cell in that class, and a lattice hit of that cell. `hitTotal` sums $bq^r$ times the cell mass over these triples. This is the sum obtained from `ClassLabels.hitTrace` in the labelling character before division by the order of the labelling group.

Indeed `ClassLabels.hitsEquiv` forgets the twist in the disjoint union of the index sets for all twists. Its inverse assigns to a triple the unique twist $-D.\mathrm{inv}(i)$. Reindexing the sum by this equivalence, the character factor is precisely the class coefficient of the label. Multiplying it by the common density and the multiplicity gives the cell mass by `Labels.mass`. This proves `ClassLabels.hitTrace_total` with the exact denominator $\# S$ for the labelling group $S$.

`InvariantCut.faceTotal` applies this construction to the projected parameter and the covolume scale of `faceHitTrace`. Thus `faceHitTrace_total` gives the coefficient as `faceTotal` divided by $\# S$. In particular, with unit coefficients the choice of a class map into $S$ has no effect (`unitFaceTrace_total`).

`topTotal_count` specializes to the top Levi and empty face. The zero vector realizes that face, and the root row identifies its face space with the top flat. For an integral row with measurable differences and unit labels, assume that the total divided by a positive integer $n$ has value $z$ in general position. Using the zero invariant in $\mathbb Z/n\mathbb Z$, `faceHitTrace_count` then gives $z=c q^r B.\mathrm{value}(\top)/n$. The cyclic group serves only to realize the required cardinality in this argument.
