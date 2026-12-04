# Cartesian squares of the affine Fourier charts

`fourierEndChartPullbacks` proves `FourierEndChartPullbacksStatement`
by establishing the following two squares over an arbitrary field.

`isPullback_puncturedEndToLine_infinity` identifies the inverse image
of the affine source line with the punctured trait at infinity. The
coordinate chart through infinity pulls that line back to the basic
open of the inverse coordinate. Its pullback to the trait is the
basic open of the uniformizer, which is the spectrum of the end field
by localization. The map on this open has coordinate \(1/t\).

`isPullback_fourierProjectionCompactification_source` identifies the
affine part of the Fourier compactification with the pullback of the
standard affine chart of the source projective line. It transports
the relative projective chart square along the isomorphism between
the affine plane and the affine line over the target line.
`finiteFourierTargetTrait_origin` identifies the finite target chart
at the rational origin with the chart of coordinate \(t'\) by
evaluating its defining polynomial homomorphism at \(a=0\).

These Cartesian squares give the open restriction in the phase
\((\infty,0')\) of Laumon's local–global chart comparison, Lemme
(2.4.2.1)(ii), printed p. 162.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

`endTraitToChart_appTop_lineCoordinate` computes the section of the end ring obtained by restricting the line coordinate to its trait.
