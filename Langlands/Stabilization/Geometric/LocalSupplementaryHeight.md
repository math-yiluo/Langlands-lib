# The supplementary distribution on a family of compact inputs

For Arthur, *A stable trace formula III*, §3, pp. 28–29 and 38–39,
consider the stable row in (3.2′) and its extension to singular
arguments. This module derives its height formula. The compact row
\(U\) is linear on the stable geometric arguments, and \(q_b(f)\)
is a compact input depending linearly on the original test \(f\).
`AuxiliaryHeight.byStableHeight` is the bilinear pairing
\[
  (\delta,f)\longmapsto
    \sum_b U(\operatorname{stablePart}_b\delta)(q_b(f)).
\]

`finite_parts` uses the decomposition into semisimple fibres. Each
summand has at most one nonzero height component, and finite support is
preserved by addition. This proves finiteness for the sum of linear
forms `sliceRow`, so evaluation commutes with the sum. For an argument
supported on one fibre, only that height can contribute. In particular
a regular evaluation uses the compact input at its own height.

`SupplementaryDatum.RealizesAt` requires agreement of the pairing with
the value of an almost compact class, and vanishing of the map at places
where the localization of the global datum is nonelliptic. Linearity
gives the equivalent test on any full stable geometric basis. Separation
by the pairing proves uniqueness.

`nonellipticAt` uses the ordinary equations, the supplementary equations
and the lower induction hypotheses of `NonellipticDescent` to obtain
zero for the compact row. The height sum thus vanishes, and the zero map
into the full central cuspidal space satisfies the required identities.
`LocalizedLevi.elliptic_iff` identifies this case using the original
global datum at the chosen finite place.

For `nonellipticAt` the full central target uses `H.HeightComparison D`,
the finite comparison of full heights with projected slices. The
finiteness of the sum in `byStableHeight` comes separately from the
support of the distribution.
