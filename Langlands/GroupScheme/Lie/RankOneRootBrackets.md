# Normalized opposite root vectors from rank-one central covers

`RankOneCentralCover.exists_normalizedRootVectors_of_cover` transports the
normalized bracket of opposite `SL₂` root vectors through a central cover
from `SL₂ × C`, with `C` a split torus. The torus isogeny gives an injective
pullback on characters. The torus diagram and the root comparison for a central
isogeny identify the pulled-back root with the pullback of an `SL₂` root under
the first projection.

The map from the first factor sends a root vector of `SL₂` to a vector of the
pulled-back weight. The Lie differential of each product projection commutes
with the adjoint action and with extension of coefficients. The first
projection gives the `SL₂` weight equation and the second gives the zero
component. The central cover sends the two lifted vectors to the corresponding
opposite weight spaces of its target. Its central kernel intersects the nonzero
root weight space trivially. The bracket identity survives both differentials
because they are Lie homomorphisms.

`Lie.exists_normalizedRootVectors` applies this construction to a split
maximal torus in a connected reductive group over an algebraically closed
field. A cocharacter annihilating the given root and separating it from the
independent roots gives a rank-one centralizer. The torus in the centralizer
remains maximal, and the given root pairs to zero, so its root space lifts
there. The rank-one central cover theorem supplies the group and torus maps
used above. The monomorphic inclusion of the centralizer then takes the
opposite root vectors and the identity \([[e,f],e]=2e\) to the ambient group
and preserves \(e\ne 0\).
