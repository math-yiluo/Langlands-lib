# Recovering each torsor by evaluation

A `Solution` for the datum $D$ consists of a torsor $P$ over $X$ and an
equivariant representation of the sheaf of families. This module constructs
an equivariant isomorphism `Solution.component i` from the restriction of
$P$ along $f_i:U_i\to X$ to the original torsor $P_i$. The construction
uses Yoneda and the evaluation equivalences of `TorsorClassifyingStack.Families`.

For a test scheme $V\to U_i$, `memberRoute` is the factorization of the
composite through $U_i$ itself. The equivalence `coord` projects a point
of the restriction to a point of $P$, applies the representing bijection,
and evaluates at `memberRoute`. The formula `Family.eval_map_left` expresses
compatibility of evaluation with a change of test scheme when the maps to
the same $U_i$ agree. Together with naturality of the two preceding
bijections it gives `coord_nat`.

The reindexing of a torsor involves a comparison between the iterated
pullback group and the group over $U_i$. The projection formula for
`Descent.pullbackComparison` and `Route.grp_left` identify the induced
change of group points. Applying `changeGroup_smul`,
`pullbackPointsEquiv_smul` and the equivariance of the representation now
gives `coord_smul`. Yoneda turns the natural equivalences into `localIso`,
and equivariance makes this an arrow in the torsor groupoid.

Finally `component_eval` computes this arrow at any point over a
factorization of a test scheme. The identification of the composite test
scheme with the original one has identity underlying map. Applying
`Family.eval_map_left` along it identifies the result with evaluation of
the family at precisely that factorization.
