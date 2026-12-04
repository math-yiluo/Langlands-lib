# The reduction of a finite constant field after scalar extension

The geometric-genus comparison for a proper integral curve involves the reduction of
the scalar extension of its field of constants. These algebra lemmas give the
dimension comparison used in the separable-degree bound of
[Stacks Project, Semistable Reduction, Lemma 0CEE](https://stacks.math.columbia.edu/tag/0CEE).

`isFiniteSplit_of_finite_of_isAlgClosed` applies the Artinian product theorem to a
reduced finite-dimensional algebra. Every residue field is finite over the
algebraically closed base and hence equals it. A reduced scalar extension is thus
étale. Faithfully flat descent then gives étaleness of the original finite field
extension. Conversely, separability gives formal unramifiedness after base change,
which implies reducedness over a field.

`finiteExtension_reducedTensor_finrank` applies the dimension formula for the
quotient by the nilradical. The full scalar algebra has dimension equal to the
field degree. In the inseparable case its nilradical has positive dimension.
