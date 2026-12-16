# A rational marking with prescribed away classes

A `VirtualReference.Marking` of $Y$ consists of an identification $e$ from the underlying reference object $X$ to $Y$ in the rational category, intertwining the algebra action and Frobenius, and a fixed field unit $b$ satisfying $e^*\lambda_Y=\lambda_X\rho(b)$. Inverting $e$ gives `Marking.changedBy` with scalar one, by the inverse pullback formula.

`exists_marking` assumes the division and regularity conditions, equal multipliers, an equivariant $e$, and two matches with the same away entry. The match on $Y$ uses its original polarization. On $X$ a family of prescribed changes is allowed. The theorem supplies a marking with this very $e$.

The unit from `VirtualReference.existsUnique_ratio` first gives the polarization equation without fixedness. `VirtualDatum.MatchesAway.pullback` transfers the match on $Y$ to $X$ for the constant family given by that unit. Comparing with the prescribed family by `gramRelatedAt_of_matchesAway` proves the local Gram relation everywhere away from $p$. At any one such place, `VirtualForms.fixed_of_gram` proves fixedness since the prescribed change is fixed. Existence of the place follows by taking a rational prime larger than $p$.

For every marking, `Marking.equivalent_away` converts these local relations into `VirtualChange.Equivalent` by `equivalent_iff_gramRelated`. This result concerns the away classes only. It assumes the underlying identification and does not treat the classes at $p$ or infinity.
