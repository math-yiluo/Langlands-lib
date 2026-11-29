# Extension of the power covering across zero

The affine power map `affineLinePower` sends the coordinate \(x\) to
\(x^n\); this coordinate formula, `affineLinePower_appTop`, holds for
every natural number \(n\), as does the compatibility of the power map
of the punctured line with the open inclusion
(`puncturedLinePower_comp_inclusion`).

Assume \(n>0\) for the rest of this page. The basic open of \(x^n\)
agrees with that of \(x\), so the square restricting the map to the
punctured line is Cartesian (`isPullback_puncturedLinePower`). The
affine power fixes the origin (`affineLinePower_comp_origin`).

The morphism of the affine root scheme \(r^n=x\) to the affine line is
the affine power under the isomorphism given by \(r\). The inverse lifts
the power map using the affine coordinate itself as root. The affine
power is finite: finiteness follows from the finite module of the monic
root polynomial and base change to the affine line. The finite
extension permits proper base change at the boundary of the Kummer
covering in Laumon 1987, Lemme (1.4.3.1), p. 150.
