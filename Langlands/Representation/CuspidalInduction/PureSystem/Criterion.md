# Classwise purification on an incident old cell

Fix $s<b$. For a [system](../LocalCenter/System.lean#L11) at $b$, grade
$n$ and point $x$, `System.pureAt` is a selection on $K(x,s)$. By
`keep_pureAt_iff`, it keeps a simple object $M$ exactly when there is an
old grade-$n$ cell represented by $y$ with $x$ in its closure such that

1. the restriction to $K(y,b)$ contains an object selected at $y$, and
2. for a model offered on **that cell**, $M$ is pure along the plane.

The first condition uses [`Sel.up`](../LocalCenter/Selection.lean#L68),
with the inclusion supplied by [`fixed_in_cell`](Planes.md). Occurrence
is witnessed by a nonzero map from a simple object. `incidentSel` is this
selection before requiring purity. The criterion expands both directions
of the definition, using proof irrelevance for the inclusion. No new grid
is used to choose $y$.

`PureAlong` asks for nonzero vectors fixed by each of the two radicals
intersected with the local group. The vectors need not coincide. This
test is preserved by isomorphisms by
[`occurs_of_equiv`](../FullType.lean#L24). In `pureAlong_iff`, the pair of
a model containing the point identifies its two subgroups with these
intersections by injectivity of subgroup inclusion. On simple objects
[`res_iff`](../Opposite.lean#L63) converts the test to nonzero parahoric
restriction and [`pure_iff_label`](Labels.md) identifies the inducing
Levi classes. The criterion therefore depends only on the radicals even
when the local parahoric pair is presented in different ways.

`oldStar` is the union of the closures of old grade-$n$ cells meeting
classwise support. The old constituent in the criterion immediately gives
`support_pureAt_le`. This inclusion does not require propagation or an
evaluated representation. [LeviChange](LeviChange.md) gives a way to
satisfy both tests from a single Levi constituent.
