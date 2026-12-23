# Joint diagonalization of pinned origins

For two toral points \(X,Y\), `RootComparison` requires a choice of square
roots of the ratios \(Y(\alpha)/X(\alpha)\), equal on opposite roots and
compatible with Galois transport of pairs of root values. It also requires
that for each coefficient automorphism a single Levi Weyl element correct
the prescribed lattice action for both points.

For regular \(X,Y\) over the separable closure with this comparison,
`LocalLieFamily.origins` gives a rational Levi point \(n\) such that the
distinguished representative at \(X\) and the translate by \(n\) of the
distinguished representative at \(Y\) admit a common geometric diagonalizer
with the indicated coordinates.

The proof takes the two charts from `RationalPinned.Represents`. The root
and weight identifications in `LeviCoordinates` restrict the square roots
to the pinned Levi and realize the common Weyl element on its character
lattice. Compatibility of the pinning action identifies the resulting root
permutation. These are the inputs of `PinnedTransition.common_transport`.
Its fixed left factor has rational inverse by descent of affine points.
Acting by that inverse makes the two geometric transporters equal. Inverting
this common transporter gives the diagonalizer by naturality of the tangent
map under field extension.

`ToralMatch.rootComparison` supplies the hypotheses over an unramified stage
for the extended original point and a matched nearby point. It uses the
principal square roots from `PrincipalSquareRoot` and the compatibility of
the two unramified quotient maps. The original toral chart gives the Weyl
correction, and `ToralMatch.action` shows that the same correction works at
the nearby point when the divisors of the Weyl order have valuation zero.
