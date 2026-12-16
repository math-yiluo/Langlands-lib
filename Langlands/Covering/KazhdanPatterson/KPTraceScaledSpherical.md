# Normalized spherical units outside the selected places

`SphericalPair` at a tame finite place requires two spherical coset functions
at the identity, each with value one. It includes the existence of the
characters in those formulas. The covering character must agree with the
specified coefficient character, be trivial at the split level and restrict
along the scalar power lift to the ordinary scalar character. The covering
function is pulled back to the twisted coordinates by `traceLocalEquiv`.

`scaledSphericalPair` proves this condition for the central averages of
`scaledLinearUnit` and `scaledCoverUnit`. It assumes the two characters are
unramified at the indicated levels and are the restrictions of compatible
global characters. First, the twisted restriction identifies the coefficient
character on the adelic local factor. The central volume formulas of
`KPTraceUnitScale` therefore apply to both tests. Moving the volume factors
into the two Haar measures normalizes the averages at the identity. The
level and support lemmas in `KPTraceSphericalUnit` identify the spherical
functions. The level comparison yields triviality on the split level and
global compatibility gives the scalar power formula.

`TameOutside.sphericalPair` applies this computation at every finite place
outside the selected set. These normalization results use no orbital transfer
hypothesis. Their purpose is to provide the starting functions and characters
for `tameWordMatch`.
