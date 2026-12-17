# From patching schemes to patching torsors

`FppfTorsor.Cartier.equivalence` assumes `IsCartierPatch I i j` and the two
scheme patching properties `AffineObjects i j` and `AffineArrows i j`.
It proves that `restrictPatch G i j` is an equivalence for an affine flat
group scheme $G$ locally of finite presentation over the base. The argument
uses the groupoid and reindexing conventions of `TorsorPatch`.

## Objects

`essSurj` starts with the model and action of `TorsorCartier.Action`.
Surjectivity and the invertible shear give local finite presentation by
descent, yielding a global torsor $L$. Each chart provides a Cartesian
square and hence an isomorphism from the given local scheme to the actual
restriction of $L$. On points, both local actions project to the action of
$L$, so the isomorphism is equivariant. This is `Chart.component`.

`Model.comparison` checks the two components against the overlap arrow.
Maps to a reindexed torsor are determined by projection to the original
torsor. The projected maps into the second restriction of $L$ agree after
projection to its base by the slice equations. They agree after projection
to $L$ by the model compatibility and `restrictPatch_e_fst`. This gives an
arrow in the patch groupoid, hence the required isomorphism.

## Arrows

`Chart.transport` interprets a local arrow on points of the original
schemes. For an arrow between two restricted patches, `Model.send_eq`
identifies the two operations on the overlap. `full` glues them by
`LocalMap.glue`. Local inverse isomorphisms solve the inverse problem on
points uniquely, so `AffineArrows.isIso` makes the glued map invertible.
The equivariance equation on the product of the group and the source
torsor follows by `AffineArrows.ext` from the local equivariance equations.
Evaluating on the two coordinates of an arbitrary point gives the
pointwise law required by `FppfTorsor.Hom`.

`Chart.realizes_pullback` identifies the transport of an actual pullback
arrow with the action of the global map on points. The universal local
point recovers an arrow from its transport (`Chart.transport_inj`), so
the glued arrow has the prescribed restrictions. Finally `faithful` uses
`AffineArrows.ext` and the same formula for the transport of a pullback.
