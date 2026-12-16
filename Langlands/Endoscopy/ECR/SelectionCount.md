# Recovering the selected fixed constituent

For a representation with an involutive extension, `Series` records fixed irreducible steps and pairs of exchanged irreducible summands. This module relates ordinary character tests on the whole representation to the fixed terms used in twisted selection. It gives an internal criterion for the restriction argument in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2 and Corollary C.4.2.

Let $P$ take equal values on the two members of every exchanged pair and let $Q$ imply $P$. Use the linear counters of `OrdinaryMultiplicity` on the character of an admissible representation with such a series.

* If the $P$ count is zero, `Counter.none_fixed` rules out every fixed occurrence by emptiness of the filtered set of indices.
* If the $P$ count is one, `Counter.refine_single` finds the unique fixed index satisfying $P$ and proves that it satisfies $Q$ whenever the $Q$ count is nonzero. Indeed, the count of one excludes all accepted pairs since they would contribute twice. If the unique index also failed $Q$, both members of every pair and every fixed index would fail $Q$. Linearity and the ordinary series formula would make its count zero. Only $P$ needs exchange symmetry.

For a product $H\times K$, take the outer test for an admissible irreducible $\tau$ with an involutive extension and refine it by requiring the multiplicity representation to be equivalent to a prescribed irreducible $\pi$ of $K$. `Selection.absent_of_count` turns the zero count into absence from `Selection.ofFixed`. Under the two count hypotheses above, `Selection.singleOfCounts` produces a `Selection.Single` with the outer and middle equivalences at the unique index. These identifications use `outer_fixed` and `middle_fixed` on the graded pieces. The hypotheses on counts still require an ordinary character computation for the particular Jacquet module.
