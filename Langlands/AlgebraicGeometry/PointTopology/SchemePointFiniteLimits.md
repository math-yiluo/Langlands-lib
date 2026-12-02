# Finite limits of topologized relative scheme points

`schemePointTopCatPreservesPullbacks` equips `schemePointTopCatFunctor`
with preservation of pullbacks. On a pullback of schemes over `Spec R`,
`schemePullbackPointHomeomorph` identifies its space of `S`-points with
the subspace of compatible pairs in the product of the two spaces of
`S`-points. The two projections are exactly the point maps of the
scheme projections, so this is the pullback cone of the point maps in
`TopCat`.

The existing `schemePointTopCatPreservesTerminal` supplies terminal
object preservation. Together with pullback preservation, it gives
`schemePointTopCatPreservesFiniteLimits`. This is a categorical
consequence of the Library's canonical relative point homeomorphism
and holds under the same assumptions on the topological local value
ring `S`.
