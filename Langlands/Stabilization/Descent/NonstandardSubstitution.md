# Using the induction hypothesis on matching germs

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.8 (4) and VII.5.9 (1), pp. 830–831, replace the
unipotent stable coefficient for $G'_{\epsilon,\mathrm{SC}}$ by the
one for $\bar H_{\mathrm{SC}}$. Only the germs of the descended tests
are used in that step. The same substitution applies in the strict
inequality case of VII.9.7, p. 931.

`Presentation T V` uses the two ordinary groups and exponential
charts of `NonstandardExponential` and a `Comparison` at the places
in $V$. At each place it requires a `Specialization` of the global
triple $T$ with exactly the two group isomorphisms of the charts.
It assumes local transfer in both directions, common parameters, and
the extension and support properties of the two charts.

`Comparison.germPairs` is the complex span of the following pairs
of group tests.

* The two tests extend products of Lie algebra tests matching near
  the nilpotent fibre at each place.
* Both tests have zero exponential germ at every nilpotent tuple.

`NonstandardSubstitutionStatement` first states that, given finite
orbital slices on the first side, tensor correspondence is equivalent
to equality of the two Haar-normalized coefficient evaluations on
this span.

`Presentations` selects data for every number field, global triple,
and set of places satisfying `GoodPlaces`. For a fixed selection,
`Below n` is the induction hypothesis that the VI.5.6 tensor
correspondence holds for every such triple with induction bound
strictly below $n$. See VI.5.6, pp. 698–699, and VI.5.8, pp. 703–704.
The second assertion gives the replacement for each member of any
finite family of such triples at common $F,V$ and for the weighted
sum, with the same weights on both sides. In VII.5.9 the weight
includes $C(\tilde G)|W^{\bar H}|$.

This calculation requires the selected presentations and membership
of the descended pairs in the stated span. Constructing these data
and proving the strict bound for the relevant endoscopic data are
separate geometric problems.
