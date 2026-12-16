# Orbital matching of spherical words at a tame finite place

For a number field cover of rank $r+1\ge 2$ and a tame finite place $v$,
`MatchesSpherical` says that a spherical function and its transfer match
in the sense of `kpTraceFiniteMatch`. The covering test is written in the
local coordinates of the adelic extension and its pullback by
`traceLocalEquiv` must equal the image under transfer.

Both results below assume `KPSphericalOrbitalTransferStatement`, the local
orbital identity for the full spherical algebra. They also require a genuine
covering central character trivial on the central part of the split level
and a linear character obtained by restriction along the scalar power lift.

* `exists_matchingTransfer` applies `kpSphericalHeckeTransfer` with the
  finite place Hilbert pairing, normalized splitting, and local coefficient
  character. The existence of both basis functions and the formula for the
  image of a dominant basis function give `kpTraceCartanTransfer`. The same
  formula lets us use the orbital identity with this particular multiplicative
  map, yielding `MatchesSpherical`.
* `tameWordMatch` starts from the two spherical unit functions. It verifies
  the central kernel condition using determinant degree and the cocycle
  condition using the local diagonal formula. The standard representatives
  for a chosen uniformizer transport the ordinary compact tests by
  `kpTraceStandardCoordinate.standard`. Applying `kpTraceCartanTransfer.word`
  gives a spherical function and identifies its transfer with the covering
  insertion. `MatchesSpherical` now gives orbital matching for every ordered
  word in the standard tests and their adjoints, including the empty word.
