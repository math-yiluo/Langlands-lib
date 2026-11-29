# The original rational algebra actions on the descended Harris CM charts

Fix compact Tate-normalized representatives of a family of classes on charts
`g i : W i ⟶ S` of an admissible CM base, and a polarized descent model `R`
of a group Čech datum on the assembled abelian scheme over the coproduct of
the charts. `PolarizedCoverDescent.actionAtChart` conjugates the original
rational action of the `i`-th representative by the rationalized chart
comparison of `R`. The result is an action on the pullback of the global
abelian scheme of `R` along `g i`. This definition accepts a model of any
supplied datum.

`PolarizedCoverDescent.actionAtChart_compatible` has a narrower scope. The
charts are étale, the classes form a matching family in the connected
unpointed Harris CM presheaf at the given level, and `R` is a polarized
descent model of the datum `coverDatum` of that family. That datum is built
from the family's overlap witnesses using connected geometric-point Hom
faithfulness and geometric coarse rigidity at the level. The statement
quantifies over every connected locally Noetherian scheme `T` with maps
`a : T ⟶ W i` and `b : T ⟶ W j` having the same composite to the base. For
every element of the algebra, the two transported actions, pulled back along
`a` and `b`, agree under the canonical comparison of the two iterated
pullbacks of the global abelian scheme.

The proof uses the overlap witness of the matching family on `T`. Its
rational isomorphism intertwines the original pulled-back actions. Its lift
equation identifies the arrow of that isomorphism with the rationalized
integral overlap isomorphism. The comparison square of the descended scheme
for this datum relates that integral isomorphism to the two chart
comparisons and the canonical comparison of iterated pullbacks. Conjugation
through this square gives the equation for the transported actions.

For a model of any supplied datum and a global action whose pullback along
every chart map is the transported action of that chart,
`PolarizedCoverDescent.actionIsoAtChart` gives the equivariance of each
original chart comparison after rationalization.
