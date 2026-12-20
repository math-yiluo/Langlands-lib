# The action on the marked connected component

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.4.2, p. 95,
the marked component of the normalization of the split cameral cover
selects a subgroup of the extended Weyl group. Its elements preserving a
geometric point of the component generate the inertia subgroup. This is the
cover used for the monodromy description of Proposition 4.10.3, pp. 72–73.

`ComponentDeck` implements the restriction for any locally Noetherian
scheme $Z$ with a group action and a point $x$. The subscheme `part x` is
the open connected component. Its inclusion is also closed since its range
is the connected component of $x$. A field-valued mark factors through this
inclusion at its unique image point.

For a subgroup $U$ of the component stabilizer, `action` restricts each
automorphism by `componentHomTo`. Composition and the identity follow by
cancelling the inclusion. Restricting the inverse gives the inverse on the
component. For a scheme over a cover of a base, `overAction` gives the
restricted action over that base and `overAction_comm` preserves the
comparison with the deck action of the cover.

`fixed_iff` factors a geometric fixed point with image in the component
through its inclusion and cancels the inclusion to check fixedness. In the
other direction it composes with the inclusion. For the full stabilizer,
`inertia` uses this equivalence and the image of a generated subgroup to
identify the image of the subgroup generated on the component with
`componentInertia` in the original group.
