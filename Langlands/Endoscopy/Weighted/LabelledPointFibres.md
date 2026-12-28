# Grouping labelled points by cell and translate

Let $I$ be a finite set of indices, $X_i$ a finite label space for each $i$, and $D$ a finite groupoid in the sense of `GroupoidCardinality.IsFinite`. Suppose given an equivalence
$$
 C\simeq \operatorname{Discrete}\left(\coprod_{i\in I}X_i\right)\times D.
$$
`PointFibres.ofLabels` constructs `PointFibres` over $I$ with underlying category $C$. `mass_ofLabels` proves the formula
$$
 \operatorname{mass}(i)=\#X_i\,\operatorname{stableCard}(D),\qquad
 \operatorname{stableCard}(D)=\sum_{[d]}\frac{1}{\#\operatorname{Aut}(d)}.
$$

The representatives over $i$ are indexed by $X_i\times\operatorname{Skeleton}(D)$. Send each pair to the inverse image under the equivalence of its discrete label and chosen representative in $D$. An isomorphism between images induces equality of discrete labels and of the two classes in $D$. The unit of the equivalence and the skeleton isomorphisms give surjectivity onto the classes of $C$. This also proves finiteness of the class set, while the equivalence gives the groupoid property and finiteness of automorphism groups. Full faithfulness and the singleton endomorphism set of each discrete label identify the automorphism order with that of the representative in $D$. Summing over the product gives the formula.

## Application to based truncation

For `UnitCoeffLabels` on chamber cells, take $I$ at a twist $l$ to index a class with invariant $-l$, a cell in it, and a lattice translate hitting the based face body. This set is finite by discreteness of the lattice and compactness of the face bodies. The family `hitLabels` uses the cell's compact labels for every hit. Suppose the twisted categories have the displayed product decompositions with a common residual groupoid of cardinality $bq^r d$, where $d$ is the common real density from `PositiveCellLabels`. Suppose also that the character sums of the prescribed traces count the twisted categories. `UnitCoeffLabels.twistedPoints` uses the formula above and `UnitCoeffLabels.residual` to obtain the required `TwistedPoints` for the trivial class character. The equivalences, residual cardinality and trace identity are inputs to this construction.
