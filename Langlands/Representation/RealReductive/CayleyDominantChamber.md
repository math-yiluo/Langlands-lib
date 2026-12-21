# Lifting dominant chambers at a Cayley wall

Fix a parameter on a compact Cartan. The lemma
`dominantChambers_of_closed_under_reversal` gives a way to prove a property
of every positive system for which this parameter is dominant. It suffices
that the property holds for at least one system, implies positivity and
dominance, and persists under reversal of each positive singular root.

Indeed, choose a system with the property minimizing the number of its
roots absent from the target system. The opposite of any missing root
belongs to the target, so dominance in both systems makes the root
singular (`IsDominant.singular_of_notMem`). Reversing it strictly decreases
the finite discrepancy. Thus one system is contained in the other, and
the choice of one sign per root implies equality.

For a real root triple with a compact inverse Cayley Cartan and a parabolic
pair with split part that of the original theta-stable Cartan,
`HasSignedWallLift` records a finite choice of ambient positive roots
apart from the distinguished inverse Cayley root. The enlarged set must
satisfy `IsCompactRegularWall`, give the prescribed residual sign, and
induce the requested chamber on the connected zero Levi.

In a connected group, `hasSignedWallLift_of_dominant` starts with one
compact-regular wall at $\lambda$. Every positive system for which
`wallLeviConnectedParameter` of $\lambda$ is dominant then has a lift
with that same sign. The initial system and dominance descend by
`wallLeviPositiveRoots_isPositiveSystem` and `isDominant_wallLeviForm`
followed by the Cartan form equivalence. A singular root in the Levi
chamber comes from an orthogonal positive ambient root. The root pairing
is preserved, so `IsRegularOnCompactRoots.simple` makes the ambient root
simple. Reversal preserves the wall and its sign by `CayleyOrthogonalReversal`,
and induces the required reversal by `wallLeviConnectedPositiveRoots_reverse`.
This proves closure and hence the result for every dominant system.
