# The projected unit at an auxiliary place

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.8.1, p. 1242, uses X.6.1–2 at a place \(p\) where the
chosen automorphic sharp character has trivial component. A spherical
function by itself need not have zero elliptic component. The relevant
function in (6) is the projection of the unit by that character.

`Sharp.EllipticKernel K W A` gives three ways to certify that a set \(W\)
of local invariant classes contains the kernel of elliptic restriction.
In the ordinary and twisted non-torus cases it uses the triplet coordinates
of `OrdinarySpectrum` and `TwistedSpectrum`, respectively. In the particular
case of III.6.2 it uses the coordinates after `Transport.descend` and
requires the point identification to match the two compact subgroups.
These presentations include the corresponding local spectral inputs of
`SharpOrdinary`, `SharpTwisted` and `SharpRestriction`. The set \(W\) need
only contain the indicated kernel, so one may take the kernel of a linear
form already known to vanish on classes with zero elliptic component.

`GlobalAction.Auxiliary` uses the compact from the adelic level at \(p\).
`SharpAuxiliaryStatement` states that on enlarging \(V\) to \(U\), if
\(p\in U\setminus V\) and \(\chi_p=1\), the factor at \(p\) of the
enlarged tensor projected by \(\chi\) belongs to \(W\). The existence of
such a place and the propagation of vanishing to the elliptic kernel in
X.3.4 are separate inputs to the global argument.
