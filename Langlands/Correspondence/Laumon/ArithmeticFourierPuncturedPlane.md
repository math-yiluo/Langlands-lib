# Homothety over the punctured dual line

The pullback of the affine plane along the punctured dual line is a relative
affine line. Its first projection to the original affine line is base change
from the finite field. The dual coordinate is a global unit, so scaling the
relative coordinate by that unit gives an automorphism over the punctured
dual line. The inverse scales by the reciprocal unit.

The pairing of the source coordinate with the dual coordinate is the scaled
first coordinate. The open `puncturedProduct` in the relative affine line
inverts the first coordinate as well. Both projection to the first punctured
line and projection by multiplication are obtained by factoring through its
basic open. Multiplication pulls back the coordinate to the product of the two
coordinates. The pullback square for multiplication follows because multiplying
the first coordinate by the second one, which is a unit, preserves its basic open.
The points with coordinates `1` and `(1, 1)` exhibit nonempty integral opens in
the respective affine lines.

The morphisms in `Over (Spec k)` and their pullback squares express the change of
variables for arithmetic compact-support base change. This is the scaling step
in Laumon's Kummer Fourier formula, Proposition (1.4.3.2)(iii), p. 150.
