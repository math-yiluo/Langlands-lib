# Common Lie charts from paired normalizer products

`PinnedInitialStatement` starts from `PinnedData.Matched`, the
`WaldspurgerGood` prime condition and the character rank bound. It
asks for common simple words, compatible expansions of the prescribed
local groups, one transport realized by both charts, and both weight
action formulas. The two local field universes are independent. The
initial pinnings must be preserved by Galois. This hypothesis does not
enter the definition of realization for general charts.

The statement separates into three parts.

* `PinnedExpansionStatement` asks for the words and the two expansions
  whose simple index identifications differ by the given bijection.
* `PinnedTransportStatement` asks for a common transport for every such
  pair of expansions under the same hypotheses.
* `PinnedWeightStatement` asks for the weight formula for every realized
  expansion on one field. This assertion does not require the rank or
  prime bound, or preservation of the pinning.

`pinnedInitial_of_pieces` combines the first two existential conclusions
and applies the weight assertion separately to both realizations. The
module does not prove the three individual statements.

`PinnedData.Matched.of_compatible` proves a way to supply the hypotheses
from `RationalKostant.Compatible` for a common action of a finite group.
Given the index compatibility and paired products, it remains to compare
the pinned actions. On both sides the quotient of the absolute Galois
element equals the image of the same residue operator, by the two
`TameFrame.MatchesQuotient` assumptions. Cancelling the two weight
identifications gives the required equality.

The construction is derived from the normalizer action in Waldspurger,
`waldspurger-2009-changement-integrales-ponderees`, §§1.1–1.5. Writing
the products on the two sides in the same simple lifts isolates the
character values on the torus factors. Applying the corresponding
valuation shifts and leading coefficients to the root lines gives the
form of comparison used for the split Lie filtration of
`waldspurger-endoscopie-changement-caracteristique-preprint`, §§2.1–2.3.
