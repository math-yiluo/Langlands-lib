# Tangent evaluation on actual sections of a dual-number thickening

For \(X\) over a field, sections on the actual dual-number thickening over an
open of \(X\) are the dual numbers of its original sections. The equivalence
is linear over the field through the original projection. For a map from the
thickening to another scheme over the field, `tangentSectionMap` expresses its
pullback on compatible opens in these coordinates. The section-ring pullback
commutes with restriction, so `tangentSectionMap_natural` compares it on any
two nested compatible pairs of opens.

`tangentSectionEvaluation` uses the resulting point to evaluate a relative
one-form. A pulled-back unit of constant term \(r\) is the product of the
lift of \(r\) and a unique normalized unit \(1+\epsilon c\). Its epsilon
coefficient is \(cr\), and the constant term of its inverse is \(r^{-1}\).
Thus evaluation of the logarithmic differential is the coefficient \(c\)
of the normalized unit.
