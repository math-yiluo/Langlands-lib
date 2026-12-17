# Deck transformations and Weyl coordinates

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5, diagrams
(4.5.3)–(4.5.4), pp. 61–62, and §4.10, (4.10.1), p. 71, uses the
semidirect product action obtained by trivializing the outer twist.
`ToralTwist.Weyl.deckSections` constructs the `Hitchin.DeckSections`
input to that action for the scheme representing the torsor of frames.
The representing scheme may be disconnected.

Suppose $s$ on $R$ is universal for the right torsor $ρ$. The deck
transformation indexed by $d$ pulls $s$ back to $s d^{-1}$. The right
action law and uniqueness of the representing map give a **left** action
on $R$. In the frame $s$, the Weyl coordinate of $w$ is the image of the
constant section $w$ under the chart isomorphism. Pulling back the
coordinate of $d(w)$ by the deck transformation for $d$ gives the
coordinate of $w$, by the change of frame law.

`isSplitting_of_representation` proves the geometric point conditions
for any deck sections satisfying these two formulas. A locally constant
group element on a field spectrum is constant. Simple transitivity of the
torsor action therefore gives the unique deck transformation between
two points. A map from a field spectrum into a constant finite scheme
lands in a unique summand and factors through that open immersion. Over
the base its map to the summand is forced. Thus constant points give all
the Weyl coordinates bijectively, and the outer chart preserves this
bijection. The theorem assumes the universal frame and makes no existence
claim for a representing scheme or a connected reduction.
