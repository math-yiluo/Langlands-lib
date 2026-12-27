# Comparing matched pinnings through the original normalizer words

The normalization comparison in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates this reduction. It connects the placed root calculation to the scalar `MatchedPinning.relative` for an individual matched torus and compares it with the scalar for an unramified reference torus.

`rootTerm` is the Lie root product at the projected point. The input to `LieSplitting.orbit` is exactly this unit. The orbit constructor multiplies it by the character on the inverse splitting class, so the embedding in `WordData` uses the original matched Lie orbit.

`WordData` specifies the torus actions and evaluations, root signs, pinning words, Weil expansion and correction data on the given matched torus. It includes the placement into a signed action, the blocks for its simple reflections, the logarithm map and compatible pairings for the enlargements. On the dual side the adjoint coordinates are required to be injective, to commute with the projected torus and to carry the differential to the twisted quotient.

`WordData.pair` uses `raw_cycle` to restrict the two original words, and constructs their normalizer presentations using the geometric chart and dual adjoint data. `relative` applies `ReferenceCup.relative_raw`, identifying the relative constant with the inverse of the resulting scalar. `compare` uses `WordPair.Comparison.scalar_eq` on these original pairs. Thus the two calculations can use different root charts and signed models. `normalized` applies the integral calculation `UnramifiedData.relative_one` at the reference pinning.

These conclusions require the displayed data on both tori and the comparison of the original words and period maps, including compatibility of the class evaluations under the map of acting groups. The module does not assert that arbitrary matched pinnings admit such data.
