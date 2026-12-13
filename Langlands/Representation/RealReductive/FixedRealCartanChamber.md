# Chambers from the fixed real roots

This constructs the walls used in the exponent argument of Knapp,
*Representation Theory of Semisimple Groups* (1986), proof of Theorem 12.6,
printed pp. 434–436. For a Cartan element $k$ and a split direction $X$,
`fixedPositiveRoots` consists of the real roots fixed at $k$ taking positive
values on $X$. An `IsFixedWallBasis` is a finite subset defining the same
closed cone by its weak inequalities, with a point on each selected wall
strictly satisfying the remaining selected inequalities.

`exists_fixedWallBasis` minimizes the number of defining inequalities.
Omitting any retained inequality gives a point violating that inequality
and satisfying all the other retained ones. A positive linear combination
of this point and $X$ can be chosen to lie on the omitted wall and satisfy
all the remaining inequalities strictly.

If no fixed real root vanishes at $X$, `IsFixedWallBasis.chamber` gives
`IsRealWallChamber` for any choice of normalized real triples of these
walls. Indeed, positive evaluation of one wall root on the coroot of
another would make the difference a fixed real root by `FixedRealCartanRoot`.
Either it or its negative would be positive at $X$. But neither orientation
can be nonnegative throughout the cone, as shown by evaluating at the two
wall points. The direction $X$ itself supplies strict positivity.
