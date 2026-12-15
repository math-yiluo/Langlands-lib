# Swapping two removed roots

`Langlands.Aubert.Twisted.twoRootOrientation` proves `TwoRootOrientationStatement`
using the decreasing wedge coordinates of [Orientation](Orientation.md).
With \(J=\varnothing\), both roots belong to \(s\). Of the four ordered pairs
in \(s\times s\), only \((0,1)\) has first entry strictly smaller than the
second. The swap sends it to \((1,0)\), so it survives the inversion filter.
Lean computes the filtered cardinality \(1\) by decidability.

In these coordinates `orientationMap` acts by multiplication by
\((-1)^{\mathrm{inversionCount}}\). Substituting the count gives
\((-1)^1 z=-z\) for every complex coordinate \(z\). This is the sign from
reordering \(e_0\wedge e_1\) into the chosen basis \(e_1\wedge e_0\).
