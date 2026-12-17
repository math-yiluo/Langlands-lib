# The mark and group action on the split cameral curve

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §§5.3.1 and
5.4.1–3, printed pp. 93–96, forms the product of the cameral curve with the
connected splitting cover and marks it by the pair of lifts at infinity.
The same construction makes sense over the entire pointed scheme.

For a family `a` of characteristics, `pointedSpace` views the scheme of
regular toral lifts at a fixed rational point `x` over the ground base.
`pointedParameter` pulls the characteristic back along the forgetful map.
`pointedToralLift` reads off the toral coordinate of the universal lift.
Taking `a` to be the evaluation parameter gives the pointed Hitchin base.

The group scheme `H` acts on the toral scheme and preserves its map to the
characteristic scheme. `DeckSections.IsSplitting` asks that the deck group
`D` act simply transitively in each geometric fibre of the splitting cover
`P`, and that each frame give a bijection from `W` to the corresponding
geometric fibre of `H`. The change of frame law is in `DeckSections`.
The statement assumes separately that `P` is finite étale and surjective.
Connectedness is unnecessary for this construction. The action
`splitCameralAction` uses the frame *after* moving by the deck transformation,
in accordance with the left action convention in `SplitAction`.

`MarkedSplitCameralStatement` asserts that the resulting cover of the curve
family is finite, flat and surjective. A rational lift `r` of `x` to `P`
gives a unique section with the prescribed parameter, toral coordinate and
splitting coordinate (`IsSplitMark`). The statement furnishes a
`MarkedCoverFamily` with this section, this action and the regular open of
the pulled back characteristic. Its conditions include étaleness there,
simple transitivity on geometric fibres there and an order condition on
elements with fixed points. The latter uses invertibility of the order of
`W` in the ground field. A fixed point forces the deck component to be
trivial, so the order of `D` need not be invertible.
