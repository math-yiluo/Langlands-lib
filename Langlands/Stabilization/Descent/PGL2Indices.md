# Three indices and the stable fibre of the involution

`PGL2IndicesStatement` transfers the field and scheme calculations to any
`GeometricCoefficients.Input` over the rationals with the specified untwisted
point. It uses Mœglin–Waldspurger, vol. 1, I.4.4 (pp. 81–82) and vol. 2,
VI.2.3(7) (p. 626), VII.1.9 (pp. 767–768), VII.3.2 (pp. 788–789), and
VII.5.8 (pp. 828–830). No condition on an orbital integral is needed here.

Write $Z$ for the full centralizer and $T$ for its neutral component. `Counts`
keeps three objects separate. The rational quotient $Z(\mathbb Q)/T(\mathbb Q)$
is `DescentRationalXi.Rational`, the geometric quotient uses `DescentXi.connected`
over the algebraic closure, and the Galois-fixed cosets are `Input.FixedXi`.
The first two orders are both two by the inverse image description and the two
matrix cosets. The representatives $1$ and $[\mathrm{diag}(1,-1)]$ are rational,
so all geometric cosets are fixed. This also gives failure of `DescentNeutral.Test`.
`DescentRationalXiStatement` expresses the order of the fixed quotient as a
product, leaving order one for the kernel of $H^1(T)\to H^1(Z)$. The parallel
`TwistedElliptic` orders `iota` and `tildeIota` use the stable subgroup, which
agrees with $T$ in this example.

For stable conjugacy the Galois differences of the transporter must lie in
$T$. Thus the transported lift of $M$ is rational, and the field calculation
identifies the stable orbit with the single rational orbit. The last conclusion
is an equality of sets for the actual summation fibre defining
`Input.Parameters.invariant`. It follows from the stable class condition and
injectivity of the parameter map. Neither the two rational component cosets nor
the two scalar signs give a second term in this fibre.
