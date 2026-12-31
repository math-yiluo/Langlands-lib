# Projecting matching pairs along an auxiliary map

For the global factors of Arthur, *A stable trace formula I*, §4,
(4.1)–(4.4), a change of auxiliary data must respect localization of
the adelic pair and rationality of the target of a base pair. The
weighted pullback uses the inverse character of the change of embedding
as in §6, pp. 82–83.

`Auxiliary.Map.localPoints_atPlace` proves that the map on local target
points commutes with taking the place coordinate of the adelic map.
After applying the injective map to points over the completion, the
two localization isomorphisms cancel. Naturality for the coefficient
equivalence and then for affine points gives the result.

`TransferSetup.projectPair` applies the map on regular rows, leaving
the matching source point unchanged. It uses strong regularity and
the image equivalence for the auxiliary projection. `projectAdelic`
keeps the source component and source adele and maps the target adele.
The local calculation verifies the target coordinates. `projectBase`
uses naturality of the diagonal rational point to give a base point.
Throughout, the finer setup uses the source levels of the coarser one.

`WeightedPullback.eventually_integral` applies restrictedness of the
integral levels to the target adele. Off the exceptional set the target
level is the integral subgroup. Returning from the completion model
shows that the actual target point belongs to this level at almost
every place. The integral condition of a weighted pullback then implies
`finite_multiplier`, finite multiplicative support on any adelic pair.

For the pullback of a cocenter character, `finprod_baseWeight` applies
this support result to the finer rational base point. All sufficiently
large finite products equal the finite-support product. The limit
computed by `baseWeight_tendsto` therefore makes this product one.
The specialization uses the central map, normalized Weil pairing,
analytic hypotheses of the weighted pullback and the finer transfer
data.
