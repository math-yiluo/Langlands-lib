# The action of the adelic centralizer in marked and unmarked coordinates

For a cyclic family of indexed orbits with its geometric tests, use the
integral cosets on each branch as the local spaces in `BranchSplitting`.
Take the origin condition there to be equality to the identity coset. Given
such a splitting, `pairEquiv` composes `integralBranchEquiv` with the splitting
bijection. It gives marked tuples and unmarked labels for all integral adelic
cosets.

By stability of each test, translation by an adelic centralizer element acts on
the integral locus and acts separately on every local space. On the underlying
cosets, `branchCoset_embed` gives the local formula. If the marked equivalences
intertwine this translation with specified maps of the marked factors and the
unmarked equivalences intertwine it with multiplication by a given away class,
`pairEquiv_translate` gives the corresponding formula on pairs. Equality of the
away classes is checked on the unmarked closed points.

Suppose a geometric cut keeps exactly the integral cosets whose pairs satisfy
a predicate. The equivalence `cutPairEquiv` restricts the preceding bijection
to the two retained sets. For example, for a degree cut with the cyclic tests
one needs to identify its acceptance predicate on the integral locus. Since
the geometric cut is stable under principal translations, the same component
formulas apply there for each principal element satisfying the local
intertwining hypotheses. This last assertion is `cutPairEquiv_translate`.
