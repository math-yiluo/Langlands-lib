# The stack of bundles on a family of curves

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.1, p. 56,
uses the groupoid of $G$-torsors on $X\times S$ as the fibre of
$\operatorname{Bun}_G$ at a scheme $S$. The same construction makes
sense for a scheme $X$ over an arbitrary base $B$, with $G$ a group
scheme on $X$. The order of factors in `family X S` is $S\times_B X$.

`bunStack X G` is the classifying pseudofunctor of scheme torsors on the
big site of $X$, reindexed by base change from $B$ to $X$. Each fibre is
a groupoid. The equivalence `bunStackEquivalence X G S` identifies it
with `Bun X G S` by lifting the universe of morphisms. Under this
equivalence `bunStack_map_obj` computes restriction on objects as
`Bun.restrict X G f`, the pullback of torsors along the induced map of
families followed by the comparison of the two base changes of $G$.

For affine $G\to X$, `bunStack_isStack` proves effective descent in the
big fppf topology over $B$. Indeed, `FppfTorsor.classifyingStackStatement`
gives effective descent on the big site over $X$. The functor of base
change to $X$ preserves pullbacks and covers in the induced topologies.
`StackPullback.isStack_reindex` therefore transports descent to the
pseudofunctor of bundles. This argument does not require smoothness or
properness of the family. It does not construct a smooth atlas or prove
algebraicity.
