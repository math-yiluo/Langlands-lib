# Isotypy of the exceptional residue at one finite place

`kpThetaFiniteComponentFromResidueInputs` proves single-place isotypy from local
factorization and nonvanishing of the exceptional Eisenstein residue. This is
the single-place assertion underlying Kazhdan and Patterson, *Metaplectic forms*,
§II.2, Theorem II.2.1, p. 118.

`kpThetaFiniteComponentProperties_of_residueInputs` uses local factorization
and nonvanishing for the specified cover and rank.

The local cover embeds with trivial archimedean projection. The residue limit
therefore gives both linearity and commutation with right translation by the
local cover. For each of the intertwining maps from the local principal series
into the global section space in the local factorization hypothesis, its
composition with the residue factors through the image of the local
intertwining integral. The resulting maps span the residue space, and
nonvanishing makes at least one of them nonzero.

`kpThetaFiniteComponentFromGlobalKernelAndContinuation` applies this result
using the meromorphic continuation statement and the comparison of the
Eisenstein residue with the normalized long intertwining operator. The local
factorization and nonvanishing of that operator supply the corresponding
properties of the Eisenstein residue.
