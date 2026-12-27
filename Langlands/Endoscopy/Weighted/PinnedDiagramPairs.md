# Counting the fibres of the product on rational diagram points

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, parametrizes the matching classes by products of a Lie
exponential and a torsion element. The products can repeat a class.
The count immediately before (2) uses the twists for which the
rational torsion class meets the intersected hyperspecial set.

Work in the [pinned row](PinnedDiagramCases.md). For a positioned
diagram, `PositionedDiagram.Matching` keeps the barred charts, a
descent using those charts at that very centralizer and a full set of
pairs. Given root norms, a pinning, the row comparison, a regular
fibre, barred charts and `DiagramMatchingClassesStatement`,
`exists_matching` applies [descent at the chosen centralizer](PinnedBarredDescent.md).
The charts and the matching classes theorem are inputs to this construction.

For each rational diagram point $\delta$, `leviPoint` is the rational
Levi coordinate supplied by the frame model. The row equivalence maps
$\delta$ to its inclusion. Comparing conjugation on this inclusion with
conjugation in the Levi gives `rowEquiv_levi_iff`. The integer
`diagramIndex` is the relative index of the neutral subgroup in the
centralizer of `leviPoint`. `diagramLabel` picks its representative in
the original finite sum.

`product` takes a [full pair](FullMatchingPairs.md) to the actual
geometric product, which belongs to the rational diagram locus by the
row equality and the comparison of geometric pairs with diagrams.
`covers` proves surjectivity up to rational conjugation. `all_count`
uses the [full label count](FullMatchingLabels.md) by identifying equal
labels with rational conjugacy of the products. Its two subgroup
indices use the rational twists at the given pair.

`phi` restricts this product using the equivalence from surviving
twists and ordinary Lie classes to surviving full pairs. Two rationally
conjugate values have the same twist. The restriction is finite, and
`allFibreEquiv` identifies each nonempty restricted fibre with the
entire fibre by the constancy of survival on rational conjugacy classes.
The equivalences of fibres use the conjugacy comparison and the formulas
for the Levi coordinates of `product` and `phi`.

Let $h$ be the number of surviving twists and let
$m=[Z_M(\delta)(F):M_\delta(F)]$ in the Levi coordinate. By the
[Levi count](PinnedLeviDescent.md), `multiplicity` gives $m\ne 0$ and
two alternatives. An empty restricted fibre forces every ambient
conjugate to miss the unit set. A nonempty fibre has cardinality $h/m$
and its cardinality times $m$ equals $h$. `at_phi` gives the latter
count at every restricted product.

Finally `index_phi` compares the index at that Levi point with the
index in the [average over pairs](FullMatchingAverage.md) by passing
both through the representative of the same rational class. Substituting
this equality and `label_phi` in the finite sum proves `average`,
formula (2) with the transfer term evaluated at the label of `phi`.
