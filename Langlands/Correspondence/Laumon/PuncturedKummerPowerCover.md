# The Kummer power covering of the punctured line

Let \(k\) be a field. A unit section on a scheme over \(k\) gives a
morphism to the affine line that factors through the punctured line
(`puncturedLineHomOfUnit`), and a morphism to the punctured line over
\(k\) is determined by the pullback of the coordinate
(`puncturedLine_hom_ext`). For every natural number \(n\) this
constructs the \(n\)-th power map `puncturedLinePower` of the
punctured line, with coordinate formula \(x\mapsto x^n\).

Let \(n>0\), and let \(C\) be the root scheme \(r^n=x\) of the
punctured coordinate, regarded over \(k\). Since \(x\) is a unit and
\(n>0\), the tautological root \(r\) is a unit, and it defines the map
`puncturedKummerCoverRoot` from \(C\) to the punctured line. Its
composite with the power map is the projection of \(C\)
(`puncturedKummerCoverRoot_comp_power`).

For \(n>0\) the map given by \(r\) is an isomorphism
`puncturedKummerCoverIso` from the covering scheme to the punctured
line over \(k\). Its inverse lifts the power map by taking the
punctured coordinate as an \(n\)-th root of its own \(n\)-th power.
The universal property of the root scheme and the coordinate
description of maps to the punctured line verify the inverse
identities. Under this isomorphism the projection of the root scheme
is the \(n\)-th power map. The hypothesis \(n>0\) is used: it makes the
tautological root a unit. No hypothesis relates \(n\) to the
characteristic of \(k\), and the statements do not assert that the
power map is étale.

In the setting of Laumon 1987, Remarque (1.1.3.7), p. 140, where
\(n\ge 1\) is prime to the characteristic of \(k\) and \(k\) contains a
primitive \(n\)-th root of unity, the \(n\)-th power map is the
underlying morphism of the Kummer covering of
\(\mathbf G_m\) considered there.
