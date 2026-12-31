# Coarse classes on a geometric adelic cut via closed discs

Work under the hypotheses of `DiscBranchCharts.retainedEquiv_translate`.
Thus the geometric curve is integral, separated, smooth of relative dimension
one and topologically Noetherian over an algebraically closed field. Use a
smooth affine acting group, an affine invariant map and the gerbe presentation
on `O` with commutative affine, flat, locally finitely presented band. The
inverse image of `rs` lies in `O`, the parameter takes the complement of the
finite closed marks into `rs`, and a regular torus chart with surjective
covers is given there. Use closed-disc frames and charts, a geometric cut
and an isomorphism-closed Higgs cut satisfying `MatchesCut`.

Suppose a group isomorphism `ρ` from the adelic principal subgroup to the
generic centralizer points satisfies `MatchesPrincipal` at every element.
The retained-point bijection is equivariant for `ρ` by the translation law.
Consequently it presents the principal action on retained pairs. Surjectivity
on objects follows from the bijection, and an arrow labelled by `g` between
images lifts uniquely to the arrow labelled by `ρ.symm g`. This proves
`principalPresentation` and gives an equivalence of the two action groupoids.

`assembled` takes a retained coset to the Higgs object constructed from its
pair by `principalCoordinates`. The fully faithful functor of the action
equivalence and the individual arrow bijections of those coordinates give
`arrowEquiv` on each pair of objects. In particular this preserves automorphism
cardinalities. The argument needs no compatibility of the individual loop
arrow bijections with composition.

Given a classification of the Higgs cut by coarse points with finite
automorphism sets, `coarse` transports it first through `principalCoordinates`
and then along the action equivalence. Its value on an adelic object is the
class of `assembled` by `coarse_point`. For endofunctors on the two cuts
that agree up to isomorphism on assembled objects, `coarse_map` transfers
the prescribed action on coarse points by the defining classification
property. This allows the comparison of twists to be made object by object.
