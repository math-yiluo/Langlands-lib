# Restricting Picard component assignments to an étale chart

`Langlands.Ngo.Hitchin.picardFamilyChart` proves
[`PicardFamilyChartStatement`](PicardFamilyChart.md). The comparison
explains the change of parameter involved in restricting the Picard
component sheaves to the pointed base in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §5.5, pp. 98–99. It applies to any étale chart
$f\colon S\to A$ over $B$ with the stated pullback identity for the
parameters $c$ and $a$.

## Transport of classes

For a test $T\to S$, `index` pairs the ground map $s\colon T\to B$
with the specialized parameter on $T\times_B X$. The second entry has
a type depending on the first. `index_eq` compares this pair to the one
obtained from $T\to S\to A$. Substituting the pullback identity for $c$
and using functoriality of `Over.pullback X.hom` reduces the comparison
to two maps to $A$ with the same underlying arrow. Their maps to $B$
therefore agree, and `index_eq_of_left` identifies the pairs.

For a geometric test, `group_eq` applies this equality to the bundled
component groups. Smoothness of $J$ and affineness of the specialized
centralizers supply the group law on both sides. After identifying the
indices, the identity additive equivalence preserves each class by
heterogeneous equality. Any two such equivalences agree on every element,
which gives uniqueness in `unique_equivs`.

For an arbitrary test, `torsor_eq` first identifies the curves as objects
over the coefficient scheme, then takes the fibres of the torsor
pseudofunctor. For a lift of a geometric point to the test, `class_heq`
uses the equalities of indices at **both** the point and the test.
The maps on curves agree since they arise by pulling back the same
underlying lift. Thus the two reindexings of corresponding torsors give
the same class after transport. `values_eq` uses the defining property
of any `IsPicardChartEquiv` to express this as equality of assignments.
Transporting a torsor in each direction proves `families_eq`, the equality
of the two images of assignments from single torsors.

## Étale neighborhoods and sections

A geometric lift to $V\to S\to A$ determines its own point of $S$ by
composition with $V\to S$. In `chart_bijective` this observation both
detects equality on the composite test and constructs a preimage for every
assignment on the chart. The construction transports the value along the
equality of the two points of $A$ given by the lift equation.

`translateValues` applies the additive equivalences pointwise. This map
and `chartValues` commute with restriction, so `restrict_mem` transfers
membership in the two sets of single-family assignments on every smaller
chart test. The proof of `locally_iff` also compares the neighborhoods
that witness local membership.

* A neighborhood over $S$ gives one over $A$ by composition. Every lift
  on the composite test is covered by this argument by `lift_induction`.
* Given a neighborhood $U\to V$ over $A$, use $U\to V\to S$ as its
  étale structure map over $S$. The original lift to $U$ lies over the
  required point of $S$ because it maps to the specified lift to $V$.
  The identity on $U$ gives a morphism from the recomposed test to the
  original neighborhood over $A$. Stability under this morphism transfers
  the witnessing assignment. For Picard torsors this is
  [`PicardFamily.stable`](PicardFamilyComponentsProof.md), proved by
  reindexing torsors and comparing successive pullbacks.

The two bijections now give equality of the images of the locally
realizable assignments. Taking germs through `chartStalks` amounts to
applying `translateValues` after taking germs through the original stalk
identifications. Its injectivity preserves and reflects both injectivity
of the section map and equality of its range with the prescribed set.
This proves `represents_iff` and completes the comparison.
