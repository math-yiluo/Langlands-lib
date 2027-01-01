# One simple class along a flat

Work over a field $κ$ with invertible pro-order at every point group
$K_z$. The ambient topological group is Hausdorff and totally disconnected,
and the point groups and the common Levi subgroup are compact. All objects
are smooth, with carriers in the maximum of the group and field universes.

`inducedAt` is parahoric induction of a single object $N$ of the common Levi
of `FlatModel` at $z$. `HasFamily` asks for a simple $N$ whose induction is
isomorphic to the specified object at $x$ and is selected at every point
of the flat. The predicate on objects is a parameter so that this applies
to any selection closed under isomorphism. There is no ambient representation
in the definition. For example a simple object with trivial action satisfies
the condition for the predicate selecting simple objects with trivial action,
on any such flat through its point.

## Origin and proof

This is the class version of `FlatModel.HasType` in
[FlatExchange](../FlatExchange.lean), lines 39–45. The isomorphism replaces
the membership of an atom in a block, as justified by `Blocks.atom_iff`.
`inducedAt_simple` and `pure_iff_label` use `ind_irreducible` and
`nontrivial_res_iff_ind` in [Coefficients.Irreducible](../../Parahoric/Coefficients/Irreducible.lean),
lines 93–100 and 161–169. Purity here means nonzero parahoric restriction.
The Levi pro-order condition follows from subgroup inclusion and compactness.

`Subflat` isolates the intermediate pair and compatibility used in
[SmallerFlat](../SmallerFlat.lean), lines 18–39. In `subflat_label`, induce
$N$ to the larger Levi of the smaller flat using this fixed pair. This
object is simple. At each point, `changeInd` followed by the inverse of
`stagesInd` compares the two inductions, in the order used by
`AtPoint.specialize` in [FlatLabel](../FlatLabel.lean), lines 43–47.
`family_subflat` composes the isomorphism at the base point and transports
selection pointwise. Only this last step requires closure under isomorphism.

`constant_family` uses the ordinary pullback of the given constant simple
object as its label. The two trivial actions have identical invariant
subspaces, so simplicity passes to the pullback. `Blocks.trivial_res` and
`Blocks.recovery` identify its induction at $x$. `Blocks.trivial_ind`
proves constancy at every point, as in the atom argument of
[InitialSpread](../InitialSpread.lean), lines 19–42.
