# Extending punctured points of a quasi-affine scheme

`DiscExtension x f` asks whether the morphism from the punctured disc given by
`x` extends to the disc after the coefficient change `f`. The target is any
scheme in the same universe as the coefficient algebras. The construction
uses the disc and puncture of `Langlands.GroupScheme.Loop.Framed`.

`DiscExtension.affine` describes the extension condition for an affine target
by a single ideal of the coefficient algebra. Take the Laurent series images
of all coordinate functions and generate the ideal by their coefficients in
negative degrees. After any change of coefficients these series come from
power series precisely when the map kills the ideal. The inverse to the
power series embedding on its range then supplies the ring map and hence the
extension. This computation works with nilpotent coefficients.

`DiscExtension.quasiAffine` applies the same construction to the spectrum of
global functions. The canonical morphism of the quasi-affine scheme to this
spectrum is an open immersion. Choose equations for the closed complement.
The map on the disc lands in the open exactly when the pullbacks of those
equations generate the unit ideal. This is equivalent to their constant
coefficients generating the unit ideal. Indeed, if the ideal of power series
maps onto the coefficient ring, it contains a series with constant term one,
which is a unit. The constant coefficients come from degree zero of the
original Laurent series. Thus the open condition too is given by a fixed set
of elements before changing coefficients.

This is the coordinate argument for extending points in the proof of
Pappas and Rapoport, *Twisted loop groups and their affine flag varieties*,
Theorem 1.4, pp. 125–126, applied directly to arbitrary scheme targets of
the indicated kind. No choice of a loop representative for a torsor is
involved.
