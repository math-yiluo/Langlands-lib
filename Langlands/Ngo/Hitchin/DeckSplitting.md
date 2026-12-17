# Geometric fibers of a splitting cover

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5,
(4.5.3)–(4.5.4), pp. 61–62, passes to a finite étale splitting cover
and uses the action of a semidirect product. `DeckSections.IsSplitting`
records simple transitivity of deck transformations on each geometric
fiber with a chosen point, together with the Weyl coordinates there.

`DeckSections.IsSplitting.deckEquiv` parametrizes the fiber by the deck
group once a point has been supplied. Its injectivity gives `deck_free`
for a point written as a scheme morphism into the cover. Since the second
projection of the split action is the deck action, `right_eq_one` shows
that a geometric stabilizer has trivial image in the outer group.

The lemma `DeckSections.IsSplitting.pullback` in
`Langlands.Ngo.Hitchin.MarkedSplitCameralProof` transports the entire
splitting condition along an arbitrary base change. The adjunction between
composition and pullback identifies the two geometric fibers. Naturality
intertwines the deck transformations and the coordinate sections, preserving
both unique transitivity and the bijection on group points.
